// SPDX-License-Identifier: MIT
#pragma once
#include "stress.hpp"
#include "tundra_butterfly_bridge.cuh"
#include <array>
#include <limits>
#include <string>

namespace audit {
using namespace strata::rmsnorm_inv_test;
inline constexpr int widths[] = {64, 127, 128, 256, 300, 516, 1024, 1025, 2048};
inline constexpr StressPattern patterns[] = {StressPattern::Realistic, StressPattern::IllConditioned,
    StressPattern::Subnormals, StressPattern::LongContext, StressPattern::HalfAsym};
constexpr int max_rows = 16;
constexpr float poison = std::numeric_limits<float>::quiet_NaN();

inline std::vector<float> inputs(int cols, StressPattern pat) {
    std::vector<float> x;
    fill_stress_rows(x, max_rows, cols, pat, 0xCAFE0001ULL + cols);
    return x;
}

// Independent scalar reference: canonical low member first, no packed registers.
inline float host_order(const float* row, int cols, int tile) {
    float sum = 0;
    for (int w = 0; w < 8; ++w) {
        float a[32]{};
        for (int l = 0; l < 32; ++l) {
            const int c = 1024 * tile + 128 * w + 4 * l;
            if (c >= cols) continue;
            float s = row[c]*row[c];
            for (int j = 1; j < 4 && c+j < cols; ++j)
                s = std::fma(row[c+j], row[c+j], s);
            a[l] = s;
        }
        for (int d = 16; d; d >>= 1)
            for (int l = 0; l < d; ++l) a[l] += a[l+d];
        sum += a[0];
    }
    return sum;
}
struct Histogram {
    std::array<uint64_t,4> count{};
    void add(float a, float b) {
        const auto d = ulp_diff_f32(a,b);
        ++count[!std::isfinite(a) || !std::isfinite(b) ? 3 : d == 0 ? 0 : d == 1 ? 1 : d <= 4 ? 2 : 3];
    }
    bool clean() const { return count[0] && !(count[1] || count[2] || count[3]); }
    void print(const char* label) const {
        std::printf("%s ULP [0,1,2-4,>4/nonfinite] = [%llu,%llu,%llu,%llu]\n", label,
            (unsigned long long)count[0], (unsigned long long)count[1],
            (unsigned long long)count[2], (unsigned long long)count[3]);
    }
};
} // namespace audit
