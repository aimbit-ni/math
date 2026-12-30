// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Tundra contributors.
//
#pragma once
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

namespace strata::rmsnorm_inv_test {

enum class StressPattern : int {
    Realistic = 0,
    IllConditioned = 1,
    Subnormals = 2,
    LongContext = 3,
    HalfAsym = 4,
};

inline const char* pattern_name(StressPattern p) {
    switch (p) {
        case StressPattern::Realistic: return "realistic";
        case StressPattern::IllConditioned: return "ill_conditioned";
        case StressPattern::Subnormals: return "subnormals";
        case StressPattern::LongContext: return "long_context";
        case StressPattern::HalfAsym: return "half_asym";
    }
    return "unknown";
}

inline uint32_t splitmix32(uint64_t& state) {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return static_cast<uint32_t>(z ^ (z >> 31));
}

inline float uniform_sym(uint64_t& rng) {
    const uint32_t u = splitmix32(rng);
    return (static_cast<float>(u >> 8) * (1.0f / 8388608.0f)) - 1.0f;
}

inline uint32_t f32_bits(float x) {
    uint32_t u = 0;
    std::memcpy(&u, &x, sizeof(u));
    return u;
}

inline uint64_t ulp_diff_f32(float a, float b) {
    const uint32_t ua = f32_bits(a);
    const uint32_t ub = f32_bits(b);
    if (ua == ub) return 0;
    if (std::isnan(a) || std::isnan(b)) return 0xFFFFFFFFULL;
    auto ordered = [](uint32_t u) -> uint32_t {
        return (u & 0x80000000u) ? (~u) : (u ^ 0x80000000u);
    };
    const uint32_t oa = ordered(ua);
    const uint32_t ob = ordered(ub);
    return (oa >= ob) ? static_cast<uint64_t>(oa - ob) : static_cast<uint64_t>(ob - oa);
}

inline void fill_stress_rows(std::vector<float>& dst, int rows, int cols, StressPattern pat, uint64_t seed) {
    dst.resize(static_cast<size_t>(rows) * static_cast<size_t>(cols));
    uint64_t rng = seed ^ (static_cast<uint64_t>(pat) * 0x517cc1b727220a95ULL);
    for (int r = 0; r < rows; ++r) {
        const int outlier_col = static_cast<int>(splitmix32(rng) % static_cast<uint32_t>(cols));
        const int outlier_col2 = (outlier_col + cols / 2 + 7) % cols;
        for (int c = 0; c < cols; ++c) {
            const float u = uniform_sym(rng);
            float v = 0.0f;
            switch (pat) {
                case StressPattern::Realistic:
                    v = 0.75f * u + 0.25f * uniform_sym(rng);
                    break;
                case StressPattern::IllConditioned:
                    if (c == outlier_col) {
                        v = (u >= 0.0f ? 1.0f : -1.0f) * (2048.0f + 512.0f * std::fabs(u));
                    } else if (c == outlier_col2) {
                        v = (u >= 0.0f ? -1.0f : 1.0f) * (1024.0f + 256.0f * std::fabs(u));
                    } else if ((c & 15) == 0) {
                        v = u * 16.0f;
                    } else {
                        v = u * 1.0e-3f;
                    }
                    break;
                case StressPattern::Subnormals:
                    if ((c % 5) == 0) {
                        v = u * 1.0e-40f;
                    } else if ((c % 5) == 1) {
                        v = (u >= 0.0f ? 1.0f : -1.0f) * 1.40129846e-45f * static_cast<float>((c & 63) + 1);
                    } else if ((c % 5) == 2) {
                        v = 0.0f;
                    } else if ((c % 5) == 3) {
                        v = u * 1.0e-20f;
                    } else {
                        v = u * 1.0e-18f;
                    }
                    break;
                case StressPattern::LongContext: {
                    const float base = 320.0f + 480.0f * static_cast<float>((r * 7 + c * 3) & 31) * (1.0f / 31.0f);
                    v = base * u + ((c & 1) ? 128.0f : -128.0f) * uniform_sym(rng);
                    break;
                }
                case StressPattern::HalfAsym: {
                    // Asymmetric half-split magnitudes targeting 2-half ([0..cols/2-1] vs [cols/2..cols-1])
                    // vs adjacent-pair ([2*i, 2*i+1]) warp reduction differences (e.g. dv=64 gated RMSNorm).
                    const int half = cols / 2;
                    static constexpr float kBigScales[4] = {16.0f, 64.0f, 256.0f, 512.0f};
                    const float big = kBigScales[r & 3];
                    if (c >= half) {
                        const int j = c - half;
                        if ((j & 1) == 0 && j < half / 2) {
                            v = (u >= 0.0f ? 1.0f : -1.0f) * big * (1.0f + 0.15f * std::fabs(u));
                        } else {
                            v = 0.0f;
                        }
                    } else {
                        // Each small^2 ~ 0.4 * half_ulp(big^2) so adjacent-pair merges lose it while half-sum keeps it.
                        const float small = big * (1.0f / 4096.0f) * (0.75f + 0.5f * std::fabs(u));
                        v = (u >= 0.0f ? 1.0f : -1.0f) * small;
                    }
                    break;
                }
            }
            dst[static_cast<size_t>(r) * static_cast<size_t>(cols) + static_cast<size_t>(c)] = v;
        }
    }
}

} // namespace strata::rmsnorm_inv_test
