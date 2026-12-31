// SPDX-License-Identifier: Apache-2.0
#include "ptx_sim.hpp"
// Keep the upstream oracle (including its original mf16.hpp) independent
// from the patched host/device code under test.
#define bsmf oracle
#include "bsmf_common.hpp"
#undef bsmf
#undef BSMF_MF16_HPP
#include "bsmf_sm80_mma.cuh"
#include <cstdio>
#include <cstdlib>

using Bytes=std::vector<uint8_t>;
struct Suite {
    std::mt19937 rng{0x80b5};
    ptx_sim::Simulator sim;
    size_t runs=0,elements=0,failures=0;
    template<int W,int B>
    void compare(const Bytes& da,const Bytes& dx,int ko,const char* label) {
        const auto A=oracle::parse(da.data(),da.size());
        const auto X=oracle::parse_act(dx.data(),dx.size());
        size_t M=A.rows,N=X.rows,K=A.cols;
        const size_t ys=oracle::mf16a_ystride(M),ss=oracle::mf16a_sstride(M);
        std::vector<int8_t> x0(N*K),x1(N*K);
        auto lut=oracle::make_lut(8);
        for (size_t n=0;n<N;++n) for (size_t k=0;k<K;++k) {
            int v=lut.v[X.codes[n*X.stride+k]];
            if (v>127 || v< -127) x1[n*K+k]=int8_t(v/2);
            else x0[n*K+k]=int8_t(v);
        }
        for (bool dynamic:{false,true}) {
            size_t len=dynamic?ys*N:M*N;
            std::vector<oracle::i128> exact(M*N);
            std::vector<uint16_t> want(len),code(len,0xdead);
            Bytes scales(ss*N),got(ss*N,0xcc);
            std::vector<int64_t> hi(M*N,42);
            std::vector<uint64_t> lo(M*N,43);
            oracle::Out ref;
            ref.exact=exact.data(); ref.code=want.data();
            ref.scale=dynamic?scales.data():nullptr;
            ref.ystride=ys; ref.sstride=ss;
            oracle::mf16_scales(A.t,X.kx,ko,ref.mt,ref.E);
            oracle::gemm_ref(A,X,ref);
            bsmf::sm80::Args p{A.elem,A.relcode,A.rowcode,A.el_stride,A.rel_stride,
                x0.data(),x1.data(),X.scale,X.sstride,K,M,hi.data(),lo.data(),code.data(),
                dynamic?got.data():nullptr,ys,ss,ref.mt,ref.E,A.T,oracle::kQ.q};
            const auto before=sim.stats();
            bsmf::sm80::run_gemm<W,B>(p,N,sim);
            auto check=[&](bool ok,const char* what,size_t pos) {
                if (!ok && failures++<12)
                    std::fprintf(stderr,"%s %s[%zu] W%d B%d %zux%zux%zu xs=%d ys=%d ko=%d\n",
                        label,what,pos,W,B,M,N,K,X.scale!=nullptr,dynamic,ko);
            };
            for (size_t i=0;i<M*N;++i) check(bsmf::join128(hi[i],lo[i])==exact[i],"exact",i);
            for (size_t i=0;i<len;++i) check(code[i]==want[i],"code",i);
            if (dynamic) for (size_t i=0;i<ss*N;++i) check(got[i]==scales[i],"scale",i);
            size_t warpTiles=((M+31)/32)*((N+7)/8)*2*((K+31)/32);
            check(sim.stats().mma-before.mma==warpTiles*(B==32?2:4),"mma count",0);
            check(sim.stats().ldmatrix-before.ldmatrix==warpTiles*(B==32?3:4),"ldmatrix count",0);
            check(sim.bank_conflicts()==0,"banks",0);
            ++runs; elements+=M*N;
        }
    }

    template<int W,int B> void run() {
        for (int M:{1,7,17,31,32,33,64,97,128,130})
            for (int N:{1,7,8,9,16,33,64,65,128})
                for (int K:{32,64,96,256,576,1024}) {
                    auto a=random_tensor(rng,M,K,W,B);
                    for (bool dyn:{false,true})
                        compare<W,B>(a,random_act(rng,N,K,-4,false,dyn),int(rng()%44)+8,"random");
                }
        for (bool signs:{false,true}) for (bool dyn:{false,true}) {
            auto a=random_tensor(rng,33,1024,W,B,true);
            auto x=random_act(rng,9,1024,-1,true,dyn);
            saturate(a,signs,rng); saturate_act(x,signs,rng);
            compare<W,B>(a,x,24,"saturated");
        }
        Bytes a,x;
        make_boundary(rng,W,B,97,9,96,a,x);
        for (int ko=-9;ko<=9;++ko) compare<W,B>(a,x,ko,"boundary");
        if constexpr (B!=32) for (int K:{B,32+B,64+3*B}) {
            auto shortA=random_tensor(rng,33,K,W,B);
            compare<W,B>(shortA,random_act(rng,9,K),18,"short K");
        }
        std::printf("W%d B%d cumulative runs=%zu failures=%zu\n",W,B,runs,failures);
        std::fflush(stdout);
    }
};
int main() {
    bsmf::i128 num=bsmf::i128(140737521909768LL)*1*16777212;
    auto old=oracle::round_mf16(num,-7),fixed=bsmf::round_mf16(num,-7);
    std::printf("Track-1 witness upstream=%u fixed=%u\n",old,fixed);
    if (fixed!=32767 || bsmf::round_mf16(-num,-7)!=65535) return EXIT_FAILURE;
    Suite s;
    s.run<4,8>(); s.run<4,16>(); s.run<4,32>();
    s.run<6,8>(); s.run<6,16>(); s.run<6,32>();
    auto st=s.sim.stats();
    std::printf("%zu runs, %zu exact outputs, %llu CTAs, %llu mma, %llu ldmatrix, "
                "%llu bank conflicts, %zu failures\n",s.runs,s.elements,
                (unsigned long long)st.ctas,(unsigned long long)st.mma,
                (unsigned long long)st.ldmatrix,(unsigned long long)st.total_bank_conflicts,s.failures);
    return s.failures || st.total_bank_conflicts ? EXIT_FAILURE : EXIT_SUCCESS;
}
