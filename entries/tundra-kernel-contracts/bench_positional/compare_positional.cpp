// SPDX-License-Identifier: MIT
// MIT. Standalone numerical experiment. Optional Boost.Math headers for an independent 113-bit reference.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <vector>
#include <cstdlib>
#if __has_include(<boost/multiprecision/cpp_bin_float.hpp>)
#include <boost/multiprecision/cpp_bin_float.hpp>
using Real = boost::multiprecision::cpp_bin_float_quad;
#else
using Real = long double;
#endif
using U = uint32_t;
using Word = uint64_t;
constexpr double tau = 6.283185307179586476925286766559;
struct CS { double c,s; };
U bits(float x) { U u; std::memcpy(&u,&x,4); return u; }
float widen(U b) { U u=b<<16; float x; std::memcpy(&x,&u,4); return x; }
U trunc16(U u) { return u>>16; }
U rn16(U u) {
    if ((u&0x7fffffffu)>0x7f800000u) return (u>>16)|64u;
    return (u+32767u+((u>>16)&1u))>>16;
}
U ordered(float x) {
    U u=bits(x),a=u&0x7fffffffu;
    return (u>>31) ? 0x80000000u-a : 0x80000000u+a;
}
U ulps(float x,float y) { U a=ordered(x),b=ordered(y); return std::max(a,b)-std::min(a,b); }
CS reference(Real w,int p) {
    using std::sin; using std::cos;
    Real a=w*p;
    return {double(cos(a)),double(sin(a))};
}
CS radians(float a) { return {std::cos(a),std::sin(a)}; }
// Fixed point in turns, wrap by unsigned multiplication. Fold to nearest quarter-turn.
CS fixed_turns(Word step,int p) {
    const Word t=step*Word(p), q=(t+(Word(1)<<61))>>62;
    const Word r=t-(q<<62);
    float z=(r>>63) ? -float(Word(0)-r)*0x1p-63f : float(r)*0x1p-63f;
    float s,c;
#ifdef __APPLE__
    __sincospif(z,&s,&c);
#else
    c=float(std::cos((tau/2)*z)); s=float(std::sin((tau/2)*z));
#endif
    switch(q) { case 0:return {c,s}; case 1:return {-s,c}; case 2:return {-c,-s}; default:return {s,-c}; }
}
enum Mode {Step,Direct,Recip,Reduced32,Reduced64,Teacher,Table,Turns,Count};
const char* labels[]={"step","direct","recip","red32","red64","teacher","table64","Q64"};
struct Freq {
    Real ref;
    float step,direct,recip;
    double f;
    Word fixed;
    Freq(int b,int i,int d) {
        using std::pow;
        ref=pow(Real(b),Real(-2*i)/d);
        step=std::pow(std::pow(float(b),-2.f/d),float(i));
        direct=std::pow(float(b),-2.f*i/d);
        recip=1.f/std::pow(float(b),2.f*i/d);
        f=std::pow(double(b),-2.*i/d);
        fixed=Word(std::round((f/tau)*0x1p64));
    }
    CS run(int mode,int p) const {
        switch(mode) {
        case Step:return radians(float(p)*step);
        case Direct:return radians(float(p)*direct);
        case Recip:return radians(float(p)*recip);
        case Reduced32:{
            double a=double(p)*float(f);
            return radians(float(std::fma(-std::nearbyint(a/tau),tau,a)));
        }
        case Reduced64:{
            const double a=p*f;
            return radians(float(std::fma(-std::nearbyint(a/tau),tau,a)));
        }
        case Teacher:{
            const double a=p*f;
            const int j=int(std::nearbyint(a*(4/tau)));
            const double r=std::fma(-double(j),6.123233995736766e-17,std::fma(-double(j),tau/4,a));
            double c,s;
#ifdef __APPLE__
            __sincospi(r*(2/tau),&s,&c);
#else
            c=std::cos(r); s=std::sin(r);
#endif
            switch(j&3) {
                case 0:return {float(c),float(s)};
                case 1:return {-float(s),float(c)};
                case 2:return {-float(c),-float(s)};
                default:return {float(s),-float(c)};
            }
        }
        case Table:return {float(std::cos(p*f)),float(std::sin(p*f))};
        default:return fixed_turns(fixed,p);
        }
    }
};
double dot(CS a, CS b) { return a.c*b.c+a.s*b.s; }
struct Stats {
    double mx=0, ss=0, phase=0, shift=0, doterr=0,rel=0;
    U ulp=0,bad=0,bmax=0;
    void add(CS a,CS b,CS x,CS y,double w) {
        auto component=[&](double v,double r) {
            double e=std::abs(v-r);
            mx=std::max(mx,e); ss+=e*e;
            ulp=std::max(ulp,ulps(float(v),float(r)));
            U l=rn16(bits(float(v))),h=rn16(bits(float(r)));
            bad+=l!=h; bmax=std::max(bmax,ulps(widen(l),widen(h))>>16);
        };
        component(a.c,x.c); component(a.s,x.s);
        double e=std::abs(std::atan2(a.s*x.c-a.c*x.s,dot(a,x)));
        phase=std::max(phase,e); shift=std::max(shift,e/w);
        e=std::abs(dot(a,b)-dot(x,y));
        doterr=std::max(doterr,e); rel=std::max(rel,e/std::abs(dot(x,y)));
    }
};
void rope(int base,int d) {
    std::printf("\nbase=%d rotary_dim=%d head_dim=128\npos mode maxAbs RMS maxULP bfBad%% bfMaxULP maxRad maxTokens dotAbs dotRel\n",base,d);
    std::vector<Freq> f;
    for(int i=0;i<d/2;++i) f.emplace_back(base,i,d);
    for(int p: {0,4096,32768,131072,248000,262144,1048576,10000000}) {
        Stats st[Count]{};
        for(auto& k:f) {
            CS x=reference(k.ref,p),y=reference(k.ref,p+1);
            for(int j=0;j<Count;++j) st[j].add(k.run(j,p),k.run(j,p+1),x,y,double(k.ref));
        }
        for(int j=0;j<Count;++j) {
            auto& a=st[j];
            std::printf("%d %s %.6g %.6g %u %.6f %u %.6g %.6g %.6g %.6g\n",p,labels[j],a.mx,
                std::sqrt(a.ss/d),a.ulp,100.*a.bad/d,a.bmax,a.phase,a.shift,a.doterr,a.rel);
        }
    }
}
void check(bool ok) { if(!ok) { std::fputs("invariant failed\n",stderr); std::exit(2); } }
void exhaustive() {
    Word finite=0, mismatch=0, nan=0, lost=0, guarded=0, inf=0;
    for(Word hi=0;hi<65536;++hi) {
        check(bits(widen(U(hi)))==hi*65536);
        for(U lo=0;lo<65536;++lo) {
            U u=U(hi*65536)+lo, a=trunc16(u), b=rn16(u);
            if ((u&0x7fffffffu)<0x7f800000u) {
                ++finite; mismatch+=a!=b;
                check(b==a+U(lo>32768 || (lo==32768 && (a&1))));
            } else if ((u&0x7fffffffu)>0x7f800000u) {
                ++nan; lost+=(a&32767u)==32640u; guarded+=(b&32767u)>32640u;
            } else { ++inf; check(a==b); }
        }
    }
    check(guarded==nan && lost==131070 && finite+nan+inf==(Word(1)<<32));
    check(mismatch*131072==finite*65535);
    std::printf("\nfinite=%llu mismatch=%llu (%.9f%%) nan=%llu lost=%llu guarded=%llu inf=%llu\n",
        (unsigned long long)finite,(unsigned long long)mismatch,100.*mismatch/finite,
        (unsigned long long)nan,(unsigned long long)lost,(unsigned long long)guarded,(unsigned long long)inf);
    for(auto quant:{trunc16,rn16}) {
        int64_t sum=0,sq=0;
        int worst=0,up[2]{};
        for(int i=0;i<131072;++i) {
            int e=int(quant(U(i)))*65536-i;
            up[i>>16]+=e>0;
            sum+=e; sq+=int64_t(e)*e; worst=std::max(worst,std::abs(e));
        }
        check(sum==(quant==rn16?0:-65536LL*65535));
        double mu=sum/(131072.*65536),m2=sq/(131072.*65536*65536);
        std::printf("%s up=%d+%d sum=%lld worst=%d mean=%.10g MSE=%.10g Var=%.10g\n",
            quant==rn16?"RNE":"trunc",up[0],up[1],(long long)sum,worst,mu,m2,m2-mu*mu);
    }
}
U random_word(U& seed) {
    seed^=seed<<13; seed^=seed>>17; seed^=seed<<5; return seed;
}
double uniform(U& seed) { return random_word(seed)*0x1p-31-1.; }
void drift() {
    constexpr int n=65536;
    for(int layers:{40,52}) for(auto q:{trunc16,rn16}) {
        U seed=3907;
        double mean=0,ss=0;
        for(int i=0;i<n;++i) {
            float x=1.5f; double ref=x;
            for(int j=0;j<layers;++j) {
                float dx=float(uniform(seed)/128);
                ref+=dx; x=widen(q(bits(x+dx)));
            }
            double err=x-ref;
            mean+=err; ss+=err*err;
        }
        std::printf("layers=%d %s mean=%+.8g RMS=%.8g\n",layers,q==rn16?"RNE":"trunc",mean/n,std::sqrt(ss/n));
    }
}
// The norm certificate itself does not scan the vocabulary.
double certificate(double radius,double dh,double extra=0,double temperature=1) {
    check(radius>=0 && dh>=0 && extra>=0 && temperature>0);
    double eps=(radius*dh+extra)/temperature;
    return std::min(2*eps,eps*eps/2);
}
void head(int vocab,int mode) {
    constexpr int D=128;
    std::array<double,D> h{},dh{};
    U seed=1234567;
    for(int i=0;i<D/2;++i) {
        Freq k(500000,i,D);
        CS x=reference(k.ref,248000),y=k.run(mode,248000);
        h[i]=x.c; h[i+64]=x.s;
        dh[i]=y.c-x.c; dh[i+64]=y.s-x.s;
    }
    if(mode==Count) for(double& x:dh) x=0.01*uniform(seed);
    double norm=0,linf=0;
    for(double x:dh) { norm+=x*x; linf=std::max(linf,std::abs(x)); }
    norm=std::sqrt(norm);
    double lo=1e30,hi=-1e30,r1=0,r2=0,peak=-1e30;
    std::vector<double> z(vocab),delta(vocab);
    for(int i=0;i<vocab;++i) {
        double a=0,b=0,s=0,t=0;
        for(int j=0;j<D;++j) {
            double w=uniform(seed)*0.15625;
            a+=w*h[j]; b+=w*dh[j]; s+=w*w; t+=std::abs(w);
        }
        z[i]=a; delta[i]=b; peak=std::max(peak,a);
        lo=std::min(lo,b); hi=std::max(hi,b); r2=std::max(r2,std::sqrt(s)); r1=std::max(r1,t);
    }
    // Kahan summation of expm1(d)-d and log1p correction avoids near-zero KL cancellation.
    struct Sum { double s=0,c=0; void add(double x) { double y=x-c,t=s+y; c=(t-s)-y; s=t; } };
    Sum mass,change,remainder;
    for(int i=0;i<vocab;++i) {
        double w=std::exp(z[i]-peak),b=delta[i],r=std::expm1(b);
        mass.add(w); change.add(w*r); remainder.add(w*(r-b));
    }
    double v=change.s/mass.s, kl=(std::log1p(v)-v)+remainder.s/mass.s;
    double span=hi-lo, q=span*span/8, b2=certificate(r2,norm),b1=certificate(r1,linf);
    check(kl>=-1e-22 && kl<=q+1e-22 && kl<=b1 && kl<=b2);
    std::printf("%d %s %.8g %.8g %.8g %.8g %.8g %.8g %.8g\n",vocab,mode==Count?"cvec":labels[mode],
        norm,linf,kl,span,q,b2,b1);
}
// Single pre-head FP32 row in native endianness. R and eta are supplied upper
// bounds in the same units as W and the unscaled logits. T is an exact binary64.
double upward(double x) { return std::nextafter(x,std::numeric_limits<double>::infinity()); }
double number(const char* s) {
    char* end=nullptr;
    double v=std::strtod(s,&end);
    check(end!=s && !*end && std::isfinite(v) && v>=0);
    return v;
}
int certify(char** argv) {
    FILE* a=std::fopen(argv[2],"rb"); FILE* b=std::fopen(argv[3],"rb");
    check(a && b);
    double r=number(argv[4]),extra=number(argv[5]),temp=number(argv[6]);
    check(temp>0);
    size_t n=0;
    double ss=0;
    while(true) {
        float x,y;
        size_t i=std::fread(&x,1,4,a),j=std::fread(&y,1,4,b);
        check(i==j && (i==0 || i==4));
        if(!i)break;
        check(std::isfinite(x) && std::isfinite(y));
        if(x!=y) {
            double e=upward(std::abs(double(x)-double(y)));
            ss=upward(ss+upward(e*e));
        }
        ++n;
    }
    check(n && std::feof(a) && std::feof(b) && !std::ferror(a) && !std::ferror(b));
    std::fclose(a);std::fclose(b);
    double norm=ss?upward(std::sqrt(ss)):0;
    double eps=((norm==0 || r==0) && extra==0)?0:upward(upward(upward(r*norm)+extra)/temp);
    double bound=eps?std::min(upward(2*eps),upward(upward(eps*eps)/2)):0;
    std::printf("D=%zu L2_upper=%a eps_upper=%a KL_upper=%a (%.17g nats)\n",n,norm,eps,bound,bound);
    return 0;
}
int main(int argc,char** argv) {
    if(argc==7 && std::strcmp(argv[1],"--certify")==0)return certify(argv);
    if(argc!=1) {
        std::fputs("usage: compare_positional [--certify ref.f32 test.f32 R2 eta T]\n",stderr);
        return 2;
    }
    static_assert(sizeof(float)==4 && std::numeric_limits<float>::is_iec559);
    std::printf("reference mantissa bits=%d\n",std::numeric_limits<Real>::digits);
    for(int b:{10000,500000,1000000}) rope(b,128);
    rope(10000000,64);
    exhaustive(); drift();
    std::puts("\nV perturbation L2 Linf KL span span^2/8 certL2 certLinf");
    for(int v:{151936,202048}) for(int m:{Recip,Turns,Count}) head(v,m);
}
