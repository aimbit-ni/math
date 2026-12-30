// SPDX-License-Identifier: MIT
// Adapted from Tundra s26_tsum.cuh and hc_q8_bigblk.cu. See include/tundra/LICENSE.
#pragma once
#include <ptx_sim/cuda_bridge.cuh>
#include <cmath>
#include <cstdint>
#include <stdexcept>

namespace audit {
constexpr int INV_THREADS = 256, INV_WARPS = 8, chunk = 4 * INV_THREADS;
constexpr unsigned full = 0xffffffffu;
#ifndef PTX_SIM
__host__ __device__
#endif
constexpr int pow2_ceil(int t) { return t <= 1 ? 1 : t <= 2 ? 2 : t <= 4 ? 4 : 8; }
#ifndef PTX_SIM
__host__ __device__
#endif
constexpr int log2c(int p) { return p == 1 ? 0 : p == 2 ? 1 : p == 4 ? 2 : 3; }
inline int chunks(int cols) { return 1 + (cols - 1) / chunk; }
struct Shared { float red[INV_WARPS][8]; };

#ifdef PTX_SIM
struct Counters { uint64_t shuffles = 0, ballots = 0, stores = 0; };
inline thread_local Counters counts;
using Runtime = ptx_sim::Simulator;
#else
using Runtime = cudaStream_t;
#endif

template<int P> PTX_SIM_DEVICE int tsum_token(int lane) {
    return lane >> (5 - log2c(P));
}
template<int P> PTX_SIM_DEVICE int tsum_lane(int token) {
    return token << (5 - log2c(P));
}
template<int O> PTX_SIM_DEVICE float xmov(float x) {
#ifdef PTX_SIM
    ++counts.shuffles;
#endif
    return ptx_sim::shfl_xor_sync(full, x, O);
}
template<int O> PTX_SIM_DEVICE float tplain_bridge(float x) {
    if constexpr (O > 0) return tplain_bridge<O / 2>(x + xmov<O>(x));
    else return x;
}
template<int CNT, int O = 16> PTX_SIM_DEVICE float tsum_bridge(float* v, int lane) {
    if constexpr (CNT > 1) {
        constexpr int H = CNT / 2;
        const bool hi = (lane & O) != 0;
        for (int j = 0; j < H; ++j) {
            const float send = hi ? v[j] : v[j + H];
            const float keep = hi ? v[j + H] : v[j];
            v[j] = keep + xmov<O>(send);
        }
        return tsum_bridge<H, O / 2>(v, lane);
    } else return tplain_bridge<O>(v[0]);
}
PTX_SIM_DEVICE float gr_ssp4_x_first_bridge(float x, float y, float z, float w) {
#ifdef PTX_SIM
    return std::fma(w, w, std::fma(z, z, std::fma(y, y, x * x)));
#else
    return __fmaf_rn(w, w, __fmaf_rn(z, z, __fmaf_rn(y, y, __fmul_rn(x, x))));
#endif
}

// One block per 1024-column tile, one output per (row,tile) as in ssg.
// All lanes call the same collectives, even when no component is live.
template<int T>
PTX_SIM_DEVICE void rmsnorm_hc_down_window_bridge(const float* x, float* ssg,
                                                  int cols, int tiles, Shared& s) {
    using namespace ptx_sim;
    constexpr int P = pow2_ceil(T);
    const int tid = threadIdx.x, lane = tid & 31, warp = tid >> 5, tile = blockIdx.x;
    const int col = tile * chunk + 4 * tid;
    const int tk = tsum_token<P>(lane);
    const bool owner = lane == tsum_lane<P>(tk) && tk < T;
    const unsigned active = ballot_sync(full, true);
    const unsigned live = ballot_sync(full, col < cols);
    const unsigned writers = ballot_sync(full, owner);
    unsigned expected = 0;
    for (int k = 0; k < T; ++k) expected |= 1u << tsum_lane<P>(k);
    const int rem = cols - (tile * chunk + warp * 128);
    const unsigned prefix = rem <= 0 ? 0u : rem >= 128 ? full : full >> (32 - (rem+3)/4);
#ifdef PTX_SIM
    counts.ballots += 3;
    counts.stores += owner;
    if (active != full || live != prefix || writers != expected)
        throw std::logic_error("wrong active, column or owner mask");
#else
    if (active != full || live != prefix || writers != expected) asm volatile("trap;");
#endif
    float ssp[P] = {};
    if (col < cols) {
        for (int k = 0; k < T; ++k) {
            const float* p = x + size_t(k) * cols + col;
            ssp[k] = gr_ssp4_x_first_bridge(p[0], col+1 < cols ? p[1] : 0.f,
                col+2 < cols ? p[2] : 0.f, col+3 < cols ? p[3] : 0.f);
        }
    }
    const float v = tsum_bridge<P>(ssp, lane);
    if (owner) s.red[warp][tk] = v;
    __syncthreads();
    if (tid < T) {
        float sum = 0.f;
        for (int w = 0; w < INV_WARPS; ++w) sum += s.red[w][tid];
        ssg[tid * tiles + tile] = sum;
    }
}

#ifndef PTX_SIM
template<int T> __global__ void down_kernel(const float* x, float* ssg, int cols, int tiles) {
    __shared__ Shared s;
    rmsnorm_hc_down_window_bridge<T>(x, ssg, cols, tiles, s);
}
#endif
template<int T> inline void window(Runtime& rt, const float* x, float* out, int cols) {
    const int tiles = chunks(cols);
#ifdef PTX_SIM
    Shared s{};
    rt.launch(tiles, INV_THREADS, [&] {
        rmsnorm_hc_down_window_bridge<T>(x, out, cols, tiles, s);
    });
#else
    down_kernel<T><<<tiles, INV_THREADS, 0, rt>>>(x, out, cols, tiles);
    const auto rc = cudaGetLastError();
    if (rc != cudaSuccess) throw std::runtime_error(cudaGetErrorString(rc));
#endif
}
inline void launch_rmsnorm_hc_sliced(Runtime& rt, const float* x, float* out, int n, int cols) {
    if (n < 1 || n > 16 || cols < 1) throw std::invalid_argument("invalid shape");
    for (int c0 = 0; c0 < n; c0 += 8) {
        const int ct = n-c0 < 8 ? n-c0 : 8;
        switch (ct) {
#define DISPATCH(T) case T: window<T>(rt, x + size_t(c0)*cols, out + c0*chunks(cols), cols); break
            DISPATCH(1); DISPATCH(2); DISPATCH(3); DISPATCH(4);
            DISPATCH(5); DISPATCH(6); DISPATCH(7); DISPATCH(8);
#undef DISPATCH
        }
    }
}
} // namespace audit
