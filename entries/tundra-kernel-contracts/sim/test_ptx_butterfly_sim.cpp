// SPDX-License-Identifier: MIT
#include "matrix.hpp"
using namespace audit;
#define CHECK(x) do { if (!(x)) throw std::runtime_error(#x); } while (false)

static void diagnostics() {
    using namespace ptx_sim;
    Simulator sim;
    int caught = 0;
    for (unsigned t = 1; t < 32; ++t) {
        try {
            sim.launch(1,32,[&] {
                const auto l = threadIdx.x;
                const unsigned mask = ballot_sync(full, l < t);
                CHECK(mask == (1u << t) - 1);
                if (l < t) (void)shfl_xor_sync(mask, l, 16);
            });
        } catch (const std::logic_error& e) {
            CHECK(std::string(e.what()) == "inactive shuffle source");
            ++caught;
        }
    }
    CHECK(caught == 31);
    int divergent = 0;
    for (bool warp : {false,true}) {
        try {
            sim.launch(1,32,[&] {
                if (threadIdx.x < 7) {
                    if (warp) (void)shfl_xor_sync(full, 1, 16);
                    else __syncthreads();
                }
            });
        } catch (const std::logic_error& e) {
            CHECK(std::string(e.what()) == "divergent CTA or warp collective");
            ++divergent;
        }
    }
    CHECK(divergent == 2);
    std::printf("negative controls: inactive shuffle source=%d/31 divergent warp=1 CTA=1\n",caught);
}
int main() try {
    diagnostics();
    Runtime sim;
    Histogram solo_hist, host_hist;
    uint64_t rows = 0, cases = 0, expected_ctas = 0, expected_moves = 0, expected_stores = 0;
    auto run = [&](const float* x, float* out, int n, int cols) {
        for (int i = 0; i < n; i += 8) {
            const int t = std::min(n-i,8), p = pow2_ceil(t);
            expected_ctas += chunks(cols);
            expected_moves += chunks(cols) * 256 * (p - 1 + 5 - log2c(p));
            expected_stores += chunks(cols) * 8 * t;
        }
        launch_rmsnorm_hc_sliced(sim,x,out,n,cols);
        CHECK(sim.stats().ctas == expected_ctas && sim.stats().barriers == expected_ctas);
        CHECK(counts.shuffles == expected_moves && counts.stores == expected_stores);
        CHECK(counts.ballots == 3 * expected_ctas * INV_THREADS);
    };
    std::puts("cols pattern          T      warps lane_shfl CTA_barriers rows identical_tiles");
    for (int cols : widths) for (auto pat : patterns) {
        auto x = inputs(cols,pat);
        const int tiles = chunks(cols);
        const auto start = sim.stats().ctas, moves = counts.shuffles, prior = solo_hist.count[0];
        std::vector<float> solo(max_rows*tiles,poison);
        for (int r = 0; r < max_rows; ++r) run(x.data()+r*cols,solo.data()+r*tiles,1,cols);
        for (int n = 1; n <= max_rows; ++n) {
            std::vector<float> out(n*tiles,poison);
            run(x.data(),out.data(),n,cols);
            ++cases;
            rows += n;
            for (int i = 0; i < n*tiles; ++i) {
                const float ref = host_order(x.data()+i/tiles*cols,cols,i%tiles);
                solo_hist.add(out[i],solo[i]);
                host_hist.add(out[i],ref);
                if (!solo_hist.clean() || !host_hist.clean()) {
                    std::fprintf(stderr,"T=%d cols=%d %s row=%d tile=%d bits=%08x solo=%08x host=%08x\n",
                        n,cols,pattern_name(pat),i/tiles,i%tiles,f32_bits(out[i]),f32_bits(solo[i]),f32_bits(ref));
                    return 1;
                }
            }
        }
        const auto ctas = sim.stats().ctas - start;
        std::printf("%4d %-16s 1..16 %5llu %9llu %12llu  136 %llu\n",cols,pattern_name(pat),
            (unsigned long long)(ctas*8),(unsigned long long)(counts.shuffles-moves),
            (unsigned long long)ctas,(unsigned long long)(solo_hist.count[0]-prior));
    }
    solo_hist.print("batch/solo");
    host_hist.print("batch/host");
    std::printf("PASS cases=%llu rows=%llu warps=%llu lane_shuffles=%llu warp_shuffles=%llu "
        "warp_ballots=%llu barriers=%llu stores=%llu inactive_faults=0 barrier_mismatches=0\n",
        (unsigned long long)cases,(unsigned long long)rows,(unsigned long long)(sim.stats().ctas*8),
        (unsigned long long)counts.shuffles,(unsigned long long)(counts.shuffles/32),
        (unsigned long long)(counts.ballots/32),(unsigned long long)sim.stats().barriers,
        (unsigned long long)counts.stores);
} catch (const std::exception& e) { std::fprintf(stderr,"FAIL %s\n",e.what()); return 1; }
