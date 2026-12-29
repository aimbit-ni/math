// SPDX-License-Identifier: Apache-2.0
#pragma once
#if defined(PTX_SIM)
#include "ptx_sim.hpp"
#define MMA_DEVICE inline
#elif defined(__CUDACC__)
#include <cuda_runtime.h>
#define MMA_DEVICE __device__ __forceinline__
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ < 800
#error "BSMF Tensor Core kernel requires sm_80 or newer"
#endif
#else
#error "Compile with nvcc or define PTX_SIM"
#endif
#include "mf16_fixed.hpp"
#include <stdexcept>

namespace bsmf::sm80 {
// Same field order as bsmf::cuda::Args. Null xs denotes static MF8 with
// unit multiplier and the unadjusted exponent (the CPU exact-output ABI).
struct Args {
    const uint8_t *elem, *rel, *rowcode;
    size_t el_stride, rel_stride;
    const int8_t *xk0, *xk1;
    const uint8_t* xs;
    size_t xs_stride, K, M;
    int64_t* out_hi;
    uint64_t* out_lo;
    uint16_t* out_code;
    uint8_t* out_scale;
    size_t ys, ss;
    int64_t mt;
    int E;
    const int32_t* tabT;
    const int64_t* tabQ;
};

namespace detail {
#if defined(PTX_SIM)
using ptx_sim::threadIdx;
using ptx_sim::blockIdx;
using ptx_sim::gridDim;
using ptx_sim::__syncthreads;
using ptx_sim::atomic_max;
using ptx_sim::cp_async_cg_16;
using ptx_sim::cp_async_commit_group;
using ptx_sim::cp_async_wait_group;
using ptx_sim::ldmatrix_sync_m8n8_x4_b16;
using ptx_sim::ldmatrix_sync_m8n8_x2_b16;
using ptx_sim::mma_sync_m16n8k32_row_col_s32_s8_s8_s32;
#else
MMA_DEVICE void atomic_max(uint32_t* p,uint32_t x) { atomicMax(p,x); }
MMA_DEVICE void cp_async_cg_16(void* dst,const void* src,bool pred) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    asm volatile("cp.async.cg.shared.global [%0], [%1], 16, %2;"
                 :: "r"(unsigned(__cvta_generic_to_shared(dst))), "l"(src), "r"(pred?16:0) : "memory");
#endif
}
MMA_DEVICE void cp_async_commit_group() {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    asm volatile("cp.async.commit_group;" ::: "memory");
#endif
}
template<int N> MMA_DEVICE void cp_async_wait_group() {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    asm volatile("cp.async.wait_group %0;" :: "n"(N) : "memory");
#endif
}
MMA_DEVICE void ldmatrix_sync_m8n8_x4_b16(uint32_t (&d)[4],const void* row) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    asm volatile("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%0,%1,%2,%3}, [%4];"
        : "=r"(d[0]),"=r"(d[1]),"=r"(d[2]),"=r"(d[3])
        : "r"(unsigned(__cvta_generic_to_shared(row))) : "memory");
#endif
}
MMA_DEVICE void ldmatrix_sync_m8n8_x2_b16(uint32_t (&d)[2],const void* row) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    asm volatile("ldmatrix.sync.aligned.m8n8.x2.shared.b16 {%0,%1}, [%2];"
        : "=r"(d[0]),"=r"(d[1]) : "r"(unsigned(__cvta_generic_to_shared(row))) : "memory");
#endif
}
MMA_DEVICE void mma_sync_m16n8k32_row_col_s32_s8_s8_s32(uint32_t (&d)[4],
        const uint32_t (&a)[4],const uint32_t (&b)[2],const uint32_t (&c)[4]) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    asm volatile("mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32 "
                 "{%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};"
        : "=r"(d[0]),"=r"(d[1]),"=r"(d[2]),"=r"(d[3])
        : "r"(a[0]),"r"(a[1]),"r"(a[2]),"r"(a[3]),"r"(b[0]),"r"(b[1]),
          "r"(c[0]),"r"(c[1]),"r"(c[2]),"r"(c[3]));
#endif
}
#endif

struct alignas(16) Row {
    int8_t v[32];
    MMA_DEVICE int8_t* half(unsigned r,unsigned h) { return v+16*(h^((r>>2)&1)); }
};
struct alignas(16) Stage {
    uint8_t packed[32][32];
    Row x[2][8];
};
struct Shared {
    Stage stage[2];
    Row a[2][32];
    int scaleT[32];
    uint32_t need[8];
};

// One warp per 16x8 output tile, two warps per 32-row output scale block.
// MF6 tiles start at byte 24*t. Fetch the enclosing aligned 32-byte
// window, skipping its first eight bytes on odd t. No row over-read.
template<int W,class Params>
MMA_DEVICE void prefetch(Stage& s,const Params& p,size_t N,size_t tile) {
    unsigned id=threadIdx.x;
    if (id<32) {
        unsigned n=id%8, h=(id/8)%2, plane=id/16;
        size_t col=blockIdx.x*8+n, k=32*tile+16*h;
        const int8_t* x=plane?p.xk1:p.xk0;
        bool valid=col<N && k+16<=p.K && (col*p.K)%16==0;
        cp_async_cg_16(s.x[plane][n].half(n,h),valid?x+col*p.K+k:x,valid);
    }
    if (W==6 || id<32) {
        unsigned r=id%32, h=id/32;
        size_t m=blockIdx.y*32+r, off=(tile*(4*W)/16)*16+16*h;
        bool valid=m<p.M && off<(p.K*W+7)/8;
        cp_async_cg_16(s.packed[r]+16*h,valid?p.elem+m*p.el_stride+off:p.elem,valid);
    }
    cp_async_commit_group();
}

template<class Params>
MMA_DEVICE void retire(Stage& s,const Params& p,size_t N,size_t tile) {
    cp_async_wait_group<0>();
    // Static MF8 also admits short final blocks. An unaligned or partial
    // activation vector was zero-filled above. Patch only its live bytes.
    unsigned id=threadIdx.x;
    if ((p.K%16)!=0 && id<32) {
        unsigned n=id%8, h=(id/8)%2, plane=id/16;
        size_t col=blockIdx.x*8+n, k=32*tile+16*h;
        if (col<N && (k+16>p.K || (col*p.K)%16)) {
            const int8_t* x=plane?p.xk1:p.xk0;
            for (unsigned j=0;j<16 && k+j<p.K;++j)
                s.x[plane][n].half(n,h)[j]=x[col*p.K+k+j];
        }
    }
    __syncthreads();
}

template<int B,class Params>
MMA_DEVICE int relative(const Params& p,size_t m,size_t k) {
    if (m>=p.M || k>=p.K) return 0;
    size_t b=k/B;
    unsigned byte=p.rel[m*p.rel_stride+b/2];
    return p.tabT[(byte>>(4*(b%2)))&15];
}

template<int W,int B,class Params>
MMA_DEVICE void decode(Shared& sh,const Stage& s,const Params& p,size_t tile) {
    unsigned r=threadIdx.x%32, h=threadIdx.x/32;
    size_t m=blockIdx.y*32+r, k=tile*32+h*16;
    constexpr int knee=W==4?6:20, sign=1<<(W-1);
    const uint8_t* src=s.packed[r]+(W==6?8*(tile%2):0)+h*(2*W);
    int8_t* lo=sh.a[0][r].half(r,h);
    int8_t* hi=sh.a[1][r].half(r,h);
    if constexpr (B==32) {
        if (!h) sh.scaleT[r]=relative<B>(p,m,k);
    }
    for (unsigned j=0;j<16;j+=4) {
        unsigned off=j*W/8;
        unsigned packed=src[off]|(unsigned(src[off+1])<<8);
        if constexpr (W==6) packed|=unsigned(src[off+2])<<16;
        int T=B==32?1:relative<B>(p,m,k+j);
        for (unsigned z=0;z<4;++z) {
            unsigned code=packed>>(z*W);
            int mag=code&(sign-1);
            mag+=mag>knee?mag-knee:0;
            int a=k+j+z<p.K?((code&sign)?-mag:mag)*T:0;
            if constexpr (B!=32) {
                int upper=(a+64)>>7;
                hi[j+z]=int8_t(upper);
                a-=128*upper;
            }
            lo[j+z]=int8_t(a);
        }
    }
    __syncthreads();
}

template<int B,class Params>
MMA_DEVICE void compute(Shared& sh,Stage& s,const Params& p,size_t N,size_t tile,int64_t (&acc)[4]) {
    const unsigned lane=threadIdx.x%32, warp=threadIdx.x/32;
    unsigned r=warp*16+lane%16, n=lane%8;
    uint32_t x0[2],x1[2],a[4],d0[4],d1[4],u0[4],u1[4];
    const uint32_t zero[4]={};
    ldmatrix_sync_m8n8_x2_b16(x0,s.x[0][n].half(n,(lane/8)%2));
    ldmatrix_sync_m8n8_x2_b16(x1,s.x[1][n].half(n,(lane/8)%2));
    ldmatrix_sync_m8n8_x4_b16(a,sh.a[0][r].half(r,lane/16));
    mma_sync_m16n8k32_row_col_s32_s8_s8_s32(d0,a,x0,zero);
    mma_sync_m16n8k32_row_col_s32_s8_s8_s32(d1,a,x1,zero);
    if constexpr (B!=32) {
        ldmatrix_sync_m8n8_x4_b16(a,sh.a[1][r].half(r,lane/16));
        mma_sync_m16n8k32_row_col_s32_s8_s8_s32(u0,a,x0,zero);
        mma_sync_m16n8k32_row_col_s32_s8_s8_s32(u1,a,x1,zero);
    }
    for (unsigned j=0;j<4;++j) {
        size_t col=blockIdx.x*8+2*(lane%4)+j%2;
        unsigned sc=p.xs && col<N?p.xs[col*p.xs_stride+tile]:0;
        int mu=p.xs?8+int(sc&7):1;
        int dot=int32_t(d0[j])+2*int32_t(d1[j]);
        if constexpr (B==32) dot*=sh.scaleT[warp*16+lane/4+8*(j/2)];
        else dot+=128*int32_t(u0[j])+256*int32_t(u1[j]);
        acc[j]+=int64_t(dot*mu)*(int64_t(1)<<(sc>>3));
    }
}

template<class Params>
MMA_DEVICE void epilogue(Shared& sh,const Params& p,size_t N,const int64_t (&acc)[4]) {
    const unsigned id=threadIdx.x, lane=id%32;
    const size_t m0=32*blockIdx.y+16*(id/32)+lane/4, n0=8*blockIdx.x+2*(lane%4);
    if (p.out_scale) {
        if (id<8) sh.need[id]=0;
        __syncthreads();
    }
    i128 num[4]={};
    for (unsigned j=0;j<4;++j) {
        size_t m=m0+8*(j/2), n=n0+j%2;
        if (m>=p.M || n>=N) continue;
        i128 value=i128(acc[j])*p.tabQ[p.rowcode[m]];
        size_t idx=m*N+n;
        if (p.out_hi) p.out_hi[idx]=int64_t(u128(value)>>64);
        if (p.out_lo) p.out_lo[idx]=uint64_t(value);
        num[j]=value*p.mt;
        if (p.out_scale) {
            u128 mag=num[j]<0?u128(0)-u128(num[j]):u128(num[j]);
            atomic_max(sh.need+n%8,mf16a_need(mag,p.E+3));
        } else if (p.out_code) p.out_code[idx]=round_mf16(num[j],p.E);
    }
    if (!p.out_scale) return;
    __syncthreads();
    for (unsigned j=0;j<4;++j) {
        size_t m=m0+8*(j/2), n=n0+j%2;
        if (m<p.M && n<N) p.out_code[n*p.ys+m]=mf16a_code(num[j],p.E,sh.need[n%8]);
    }
    size_t n=8*blockIdx.x+id;
    if (id<8 && n<N) {
        p.out_scale[n*p.ss+blockIdx.y]=uint8_t(sh.need[id]);
        if (blockIdx.y+1==gridDim.y) {
            for (size_t m=p.M;m<p.ys;++m) p.out_code[n*p.ys+m]=0;
            for (size_t b=gridDim.y;b<p.ss;++b) p.out_scale[n*p.ss+b]=0;
        }
    }
}

template<int W,int B,class Params>
MMA_DEVICE void body(Shared& sh,const Params& p,size_t N) {
    static_assert((W==4 || W==6) && (B==8 || B==16 || B==32));
    int64_t acc[4]={};
    size_t tiles=(p.K+31)/32;
    if (tiles) {
        prefetch<W>(sh.stage[0],p,N,0);
        retire(sh.stage[0],p,N,0);
    }
    for (size_t t=0;t<tiles;++t) {
        Stage& now=sh.stage[t%2];
        Stage& next=sh.stage[(t+1)%2];
        if (t+1<tiles) prefetch<W>(next,p,N,t+1);
        decode<W,B>(sh,now,p,t);
        compute<B>(sh,now,p,N,t,acc);
        // All readers have finished with now and the decoded planes before reuse.
        if (t+1<tiles) retire(next,p,N,t+1);
    }
    epilogue(sh,p,N,acc);
}

template<int B,class Params> inline void validate(const Params& p,size_t N) {
    if (!N || !p.M || p.K%B || p.K>(1u<<22) || (p.xs && p.K%32) ||
        (p.out_scale && (!p.out_code || p.ys<p.M || p.ss<(p.M+31)/32)))
        throw std::invalid_argument("invalid BSMF shape or output layout");
}
} // detail

#if defined(PTX_SIM)
template<int W,int B,class Params>
void run_gemm(const Params& p,size_t N,ptx_sim::Simulator& sim) {
    detail::validate<B>(p,N);
    detail::Shared sh;
    sim.launch({unsigned((N+7)/8),unsigned((p.M+31)/32)},64,
               [&]{ detail::body<W,B>(sh,p,N); });
}
#else
template<int W,int B,class Params>
__global__ void gemm_kernel(Params p,size_t N) {
    __shared__ detail::Shared sh;
    detail::body<W,B>(sh,p,N);
}
template<int W,int B,class Params>
void run_gemm(const Params& p,size_t N,cudaStream_t stream=0) {
    detail::validate<B>(p,N);
    dim3 grid(unsigned((N+7)/8),unsigned((p.M+31)/32));
    Params args=p;
    void* argv[]={&args,&N};
    cudaError_t e=cudaLaunchKernel(reinterpret_cast<const void*>(gemm_kernel<W,B,Params>),
                                   grid,dim3(64),argv,0,stream);
    if (e!=cudaSuccess) throw std::runtime_error(cudaGetErrorString(e));
}
#endif
} // bsmf::sm80
#undef MMA_DEVICE
