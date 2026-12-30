// SPDX-License-Identifier: MIT
// Tundra host contract tests and scalar ports. See include/tundra/LICENSE.
#include <tundra/glimmer_tree.hpp>
#include <tundra/plugins/gguf_module_manifest.hpp>
#include <stdexcept>
#include <unistd.h>

using namespace tundra::core;
static unsigned checks;
#define CHECK(x) do { ++checks; if (!(x)) throw std::runtime_error( \
    std::to_string(__LINE__) + ": " #x); } while (false)

static void index_range() {
    struct Case { int32_t rows, ff; int64_t end, blocks; };
    for (auto c : {Case{131072,16384,2147483648LL,8388608},
                   Case{107550,19968,2147558400LL,8388900},
                   Case{67108863,32,2147483616LL,8388608}}) {
        const int32_t start[] = {0,c.rows}, groups = 1;
        // Checked builtins report overflow and store the low bits, without
        // ever evaluating an overflowing signed C++ expression.
        int32_t product, padded, end;
        const bool mul = __builtin_mul_overflow(c.rows,c.ff,&product);
        const bool add = __builtin_add_overflow(product,255,&padded);
        const bool bound = __builtin_mul_overflow(start[groups],c.ff,&end);
        const int32_t blocks = padded/256;
        const int64_t fixed = int64_t(start[groups])*c.ff;
        const int64_t grid = (int64_t(c.rows)*c.ff+255)/256;
        CHECK(mul == (c.end > INT32_MAX) && bound == mul);
        CHECK(add == !mul && blocks < 0);
        CHECK(product == end && (end < 0) == mul);
        CHECK(fixed == c.end && grid == c.blocks);
        CHECK((grid-1)*256 < fixed && fixed <= grid*256);
        const int64_t stride = std::min<int64_t>(grid,1024)*256;
        const int64_t last = (fixed-1)%stride + ((fixed-1)/stride)*stride;
        CHECK(last == fixed-1 && last+stride > INT32_MAX);
        std::printf("LoRA %dx%d blocks=%d -> %lld end=%d -> %lld overflow=%s\n",
            c.rows,c.ff,blocks,(long long)grid,end,(long long)fixed,mul ? "product" : "round-up");
    }
}

using Dist = std::array<float,3>;
template<class U,class V> static U bits(V x) {
    static_assert(sizeof(U)==sizeof(V));
    U y;
    std::memcpy(&y,&x,sizeof y);
    return y;
}

// Scalar prepare_rows at temperature 1, same descending radix and ID tie break.
static Dist prepare_rows(Dist x, float top_p, bool draft, bool fixed) {
    float peak = *std::max_element(x.begin(),x.end());
    Dist p{};
    double mass = 0;
    for (int j=0;j<3;++j) { p[j] = std::exp(x[j]-peak); mass += p[j]; }
    if (top_p < 1 && (!draft || !fixed)) {
        double need = top_p*mass;
        uint32_t prefix = 0, mask = 0;
        for (uint32_t bit=1u<<29;bit;bit>>=1) {
            mask |= bit;
            double above = 0;
            for (float w:p) if ((bits<uint32_t>(w)&mask)==(prefix|bit)) above += w;
            if (above >= need) prefix |= bit;
            else need -= above;
        }
        const float boundary = bits<float>(prefix);
        int count = int(std::ceil(need/double(boundary)));
        int lo=0, hi=2;
        while (lo<hi) {
            int mid=(lo+hi)/2, k=0;
            for (int j=lo;j<=mid;++j) k += p[j]==boundary;
            if (k>=count) hi=mid;
            else { count-=k; lo=mid+1; }
        }
        mass=0;
        for (int j=0;j<3;++j) {
            if (p[j]<boundary || (p[j]==boundary && j>lo)) p[j]=0;
            mass+=p[j];
        }
    }
    for (auto& w:p) w=float(w/mass);
    return p;
}

struct Result { int valid, decision, sibling, token; };
// One root and two children, both proposed from q. Return the first emitted token.
static Result accept_sample(Dist p, const Dist& q, int a, int b, float u, float v, float draw) {
    for (int i=1;i<=2;++i) {
        int token=i==1 ? a:b;
        float coin=i==1 ? u:v;
        int decision=q[token]>0 && coin>=0 && coin<1 ? int(double(coin)*q[token]<p[token]) : -1;
        if (decision<0) return {0,-1,i,-1};
        if (decision) return {1,1,i,token};
        double mass=0;
        for (int j=0;j<3;++j) { p[j]=std::fmax(0.f,p[j]-q[j]); mass+=p[j]; }
        if (!(mass>0)) return {0,0,i,-1};
        for (auto& w:p) w=float(w/mass);
    }
    double residual=draw*(double(p[0])+p[1]+p[2]);
    for (int j=0;j<3;++j) {
        if (residual<p[j]) return {1,0,0,j};
        residual-=p[j];
    }
    return {0,0,0,-1};
}
static void specinfer() {
    const Dist target{0,0,std::log(.5f)}, proposal{0,std::log(.2f),std::log(.4f)};
    auto p=prepare_rows(target,.75f,false,true);
    auto old=prepare_rows(proposal,.75f,true,false);
    auto q=prepare_rows(proposal,.75f,true,true);
    CHECK(p==Dist({.5f,.5f,0}) && p==prepare_rows(target,.75f,false,false));
    CHECK(old[1]==0 && q==prepare_rows(proposal,1,true,false));
    CHECK(prepare_rows({0,0,0},.5f,false,true)==Dist({.5f,.5f,0}));
    // Exact proposal weights 5:1:2 up to expf/logf rounding.
    const Dist exact{.625f,.125f,.25f};
    for (int i=0;i<3;++i) CHECK(std::fabs(q[i]-exact[i])<1.e-7f);
    auto bad=accept_sample(p,old,2,1,.5f,.5f,.5f);
    auto ok=accept_sample(p,q,2,1,.5f,.5f,.5f);
    CHECK(!bad.valid && bad.decision==-1 && bad.sibling==2);
    CHECK(ok.valid && ok.sibling==2 && ok.token==1);
    // After rejecting token 2, the residual is concentrated on 1.
    CHECK(accept_sample(p,q,2,0,.5f,.01f,.5f).sibling==0);
    // Exact quadrature: proposal bins 5/8,1/8,2/8, acceptance bins
    // 4/5,1,0. Every rejection leaves point mass on 1.
    const int tokens[]={0,0,0,0,0,1,2,2};
    int hist[3]{}, total=0;
    for (int a:tokens) for (int b:tokens) for (int u=0;u<5;++u) for (int v=0;v<5;++v) {
        auto r=accept_sample(p,exact,a,b,(u+.5f)/5,(v+.5f)/5,.5f);
        auto actual=accept_sample(p,q,a,b,(u+.5f)/5,(v+.5f)/5,.5f);
        CHECK(r.valid && actual.valid && r.token==actual.token);
        ++hist[r.token]; ++total;
    }
    CHECK(2*hist[0]==total && 2*hist[1]==total && !hist[2]);
    std::printf("SpecInfer sibling 2 valid=0 -> 1, exact histogram=[%d,%d,%d]/%d\n",
        hist[0],hist[1],hist[2],total);
}

using Dialect = ReasoningDialect;
static std::vector<int32_t> self_header() {
    return {kMuseStartId,kMuseAssistantId,kMuseSpaceToId,kMuseEqSelfId,kMuseMessageId};
}
static ReasoningGate make_gate(Dialect d, int ramp=0, int deadline=0, float alpha=2.f) {
    ReasoningGate g;
    g.configure(d,CvecGateMode::Think,2.f,alpha,0,deadline,true,ramp);
    return g;
}

static void check_gates() {
    for (auto dialect : {Dialect::MuseAtem,Dialect::QwenThink,Dialect::InklingChannel,Dialect::MistralThink}) {
        auto g=make_gate(dialect);
        auto open=self_header();
        if (dialect==Dialect::MuseAtem) {
            auto user=open;
            user[3]=kMuseEqUserId;
            g.ingest_prompt(user.data(),user.size());
            CHECK(!g.in_reasoning() && !g.should_steer(false));
        } else open={g.open_id()};
        CHECK(g.ingest_prompt(open.data(),open.size())==GateTransition::Activated);
        CHECK(g.in_reasoning() && g.t_total()==0 && g.t_think()==0);
        CHECK(g.current_scale(false)==2.f && g.current_scale(true)==0);
        g.on_generated_token(400);
        CHECK(g.t_think()==1);
        CHECK(g.on_generated_token(g.close_id())==GateTransition::Deactivated);
        CHECK(!g.in_reasoning() && g.telemetry().closed_cleanly==1);
        auto ramp=make_gate(dialect,4);
        std::vector<int32_t> ids{400};
        ids.insert(ids.end(),open.begin(),open.end());
        ids.insert(ids.end(),{401,402,403,404,g.close_id(),405});
        std::vector<float> scales(ids.size(),-1.f);
        ramp.fill_verify_scales(ids.data(),int(ids.size()),scales.data());
        CHECK(ramp.t_total()==0 && !ramp.in_reasoning());
        for (size_t i=0;i<ids.size();++i) {
            if (i) ramp.on_generated_token(ids[i]);
            CHECK(scales[i]==ramp.current_scale(false));
        }
        CHECK(scales[open.size()+1]==.5f && scales[open.size()+4]==2.f && scales.back()==0);
        ramp.fill_verify_scales(ids.data(),int(ids.size()),scales.data(),true);
        CHECK(std::all_of(scales.begin(),scales.end(),[](float s){return s==0;}));
    }
    for (int id:{kInkContentTextId,kInkEndSamplingId,kInkContentToolJsonId,kInkContentToolTextId}) {
        auto g=make_gate(Dialect::InklingChannel);
        g.on_generated_token(kInkContentThinkId);
        CHECK(g.on_generated_token(id)==GateTransition::Deactivated);
    }
    auto header=self_header();
    const int32_t exit[]={kMuseEomId,kMuseStartId,kMuseAssistantId,kMuseSpaceToId,kMuseEqUserId,kMuseMessageId};
    for (int budget=0;budget<=12;++budget) {
        auto g=make_gate(Dialect::MuseAtem,0,2);
        g.reset(budget);
        g.ingest_prompt(header.data(),header.size());
        CHECK(g.exit_sequence_len()==6);
        CHECK(g.max_tokens_before_deadline()==(budget<6 ? -1 : budget-6));
        int32_t token=-1;
        bool first=false;
        for (int j=0;j<budget-6;++j) {
            CHECK(!g.poll_deadline_token(token,first) && !first);
            g.on_generated_token(501);
        }
        int emitted=0;
        while (g.poll_deadline_token(token,first)) {
            CHECK(emitted<6 && token==exit[emitted] && first==(emitted==0));
            g.on_generated_token(token);
            ++emitted;
            CHECK(g.deadline_in_progress()==(emitted<6));
        }
        CHECK(emitted==(budget<6 ? 0:6) && g.t_total()<=budget);
        CHECK(!g.poll_deadline_token(token,first));
        if (emitted) CHECK(!g.in_reasoning() && g.telemetry().deadline_forced==1);
    }
    std::puts("ReasoningGate dialects=4 deadline budgets=13, ATEM exit always 0 or 6 tokens");
}

static void check_trees() {
    const d::TreePlan trees[]={
        {16,{-1,0,1,2,3,4,5,6,7,3,9,10,6,12,8,7},
         {0,kMuseStartId,kMuseAssistantId,kMuseSpaceToId,kMuseEqSelfId,kMuseMessageId,
          401,402,kMuseEomId,kMuseEqUserId,kMuseMessageId,403,404,405,406,kMuseEotId}},
        {16,{-1,0,0,1,1,2,2,3,3,4,4,5,6,6,7,14},
         {0,401,kMuseEomId,402,kMuseStartId,403,404,405,kMuseEotId,kMuseToId,
          kMuseSpaceToId,406,407,408,409,410}}
    };
    int paths=0;
    for (int i=0;i<2;++i) for (int ramp:{0,2,4}) {
        auto g=make_gate(Dialect::MuseAtem,ramp);
        auto header=self_header();
        if (i) g.ingest_prompt(header.data(),header.size());
        const auto snapshot=g.snapshot();
        float scales[16]{};
        const auto& plan=trees[i];
        fill_glimmer_tree_row_scales(&snapshot,&plan,scales);
        for (int r=0;r<16;++r) {
            std::vector<int32_t> path;
            for (int j=r;j>=0;j=plan.parent[j]) path.push_back(plan.ids[j]);
            std::reverse(path.begin(),path.end());
            float verify[16]{};
            g.fill_verify_scales(path.data(),int(path.size()),verify);
            auto serial=g;
            for (size_t j=1;j<path.size();++j) serial.on_generated_token(path[j]);
            CHECK(scales[r]==verify[path.size()-1] && scales[r]==serial.current_scale(false));
            ++paths;
        }
    }
    std::printf("Glimmer ATEM trees=2 nodes=16 ramps=3 matching paths=%d\n",paths);
}

// Common additive tensor rule for both metadata inspection and data loading.
// Packed projection banks have a separate contract.
static bool additive_tensor(const tundra::plugins::ManifestTensor& t, int layers, int width) {
    const std::string_view name=t.name, alias="direction_bf16.", normal="direction.";
    const bool bf=name.substr(0,alias.size())==alias;
    if (!bf && name.substr(0,normal.size())!=normal) return false;
    int32_t layer=-1;
    return detail::parse_strict_layer_suffix(name.substr(bf?alias.size():normal.size()),layer)
        && layer>=1 && layer<layers && t.n_dims==1 && t.dims[0]==uint64_t(width)
        && (t.type==30 || (!bf && t.type==0));
}

struct Fixture {
    char path[32]=".cvec-fixture-XXXXXX";
    Fixture(const std::string& name, uint32_t type, uint32_t dims) {
        int fd=mkstemp(path);
        if (fd<0) throw std::runtime_error("mkstemp");
        close(fd);
        std::ofstream file(path,std::ios::binary);
        auto pod=[&](auto v){file.write(reinterpret_cast<const char*>(&v),sizeof v);};
        auto str=[&](const std::string& s){pod(uint64_t(s.size()));file.write(s.data(),s.size());};
        pod(uint32_t{0x46554747}); pod(uint32_t{3}); pod(uint64_t{1}); pod(uint64_t{3});
        str("general.architecture"); pod(8u); str("tundra.controlvector.add");
        str("tundra.cvec.mode"); pod(8u); str("add");
        str("tundra.cvec.scale"); pod(6u); pod(1.f);
        str(name); pod(dims); pod(uint64_t{4});
        if (dims==2) pod(uint64_t{1});
        pod(type); pod(uint64_t{0});
        while (std::streamoff(file.tellp())%32!=0 && file) file.put(0);
        for (int j=0;j<4;++j) {
            if (type==30) pod(uint16_t{0x3f80});
            else pod(1.f);
        }
        file.close();
        CHECK(file.good());
    }
    ~Fixture(){std::remove(path);}
};

static void manifest() {
    using namespace tundra::plugins;
    struct Case { const char* name; unsigned type,dims; bool legacy,loaded; };
    const Case cases[] = {
        {"direction_bf16.1",30,1,false,true},{"direction.0",0,1,true,false},
        {"direction.1",0,1,true,true},{"direction.3",30,1,true,true},
        {"direction.01",0,1,true,false},{"direction.4",0,1,false,false},
        {"direction_bf16.1",0,1,false,false},{"direction.1",0,2,true,false},
        {"direction.x",0,1,false,false},{"direction_bf16.0",30,1,false,false}
    };
    int mismatch=0;
    for (auto c:cases) {
        Fixture f(c.name,c.type,c.dims);
        ModuleManifest m;
        auto inspect=inspect_gguf_file(f.path,m);
        if (!inspect) throw std::runtime_error(inspect.message);
        CHECK(m.tensors.size()==1);
        ModelGeometry model{};
        model.hidden_dim=4;
        model.layer_count=4;
        auto report=check_module_compatibility(m,ModuleKind::ControlVector,model);
        AdditiveCvecData out;
        std::string error;
        const bool loaded=load_additive_cvec_gguf(f.path,4,4,-1,-1,out,error);
        const bool unified=additive_tensor(m.tensors.front(),4,4);
        if (report.ok()!=c.legacy || loaded!=c.loaded || unified!=loaded)
            throw std::runtime_error(std::string(c.name)+" "+report.message+" "+error);
        CHECK(report.ok()==c.legacy && loaded==c.loaded && unified==loaded);
        if (loaded) CHECK(out.active_layers==1 && out.direction_f32[out.min_layer*4]==1.f);
        mismatch+=report.ok()!=loaded;
    }
    CHECK(mismatch==4);
    std::printf("GGUF fixtures=10 manifest/loader disagreements=%d unified=0\n",mismatch);
}

int main() try {
    index_range();
    specinfer();
    check_gates();
    check_trees();
    manifest();
    std::printf("PASS CPU checks=%u\n",checks);
} catch (const std::exception& e) { std::fprintf(stderr,"FAIL %s\n",e.what()); return 1; }
