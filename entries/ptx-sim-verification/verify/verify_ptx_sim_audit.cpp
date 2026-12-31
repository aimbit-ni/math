// SPDX-License-Identifier: MIT
// Runs the witnesses of the Lean library on the unmodified ptx-sim v0.2.0 header.
#include <ptx_sim/cuda_bridge.cuh>
#include <cstdio>
#include <cstdlib>
#include <string>

using namespace ptx_sim;

static unsigned long long checks = 0;
#define CHECK(expr)                                                                                \
    do {                                                                                           \
        ++checks;                                                                                  \
        if (!(expr)) {                                                                             \
            std::fprintf(stderr, "%s:%d: failed: %s\n", __FILE__, __LINE__, #expr);                \
            std::exit(1);                                                                          \
        }                                                                                          \
    } while (false)

// Message of the exception, or an empty string.
template <class F> std::string outcome(F fn) {
    try {
        fn();
    } catch (const std::exception& e) {
        return e.what();
    }
    return "";
}

const Schedule schedules[] = {Schedule::fifo, Schedule::reverse, Schedule::round_robin_warps};
const char* const no_barrier = "cross-thread read of cp.async without barrier";
const char* const in_flight = "shared read races with unretired cp.async";
const char* const overlap = "overlapping in-flight cp.async";
const char* const overwrite = "unsynchronized cp.async overwrite";
const char* const missing_lane = "sync mask names lanes outside blockDim";

// ---- 1. shfl.sync ----

enum Mode { index_mode, butterfly, up, down };

// Pseudocode of the PTX ISA. mask5 = 31 bounds the operand, the segment mask is 32 - width.
unsigned isa_source(Mode mode, unsigned i, unsigned arg, unsigned width) {
    int lane = int(i), b = int(arg & 31), segment = int(32 - width);
    int max_lane = (lane & segment) | (31 & ~segment), min_lane = lane & segment, j = 0;
    bool valid = false;
    switch (mode) {
    case index_mode:
        j = min_lane | (b & ~segment), valid = j <= max_lane;
        break;
    case butterfly:
        j = lane ^ b, valid = j <= max_lane;
        break;
    case up:
        j = lane - b, valid = j >= min_lane;
        break;
    case down:
        j = lane + b, valid = j <= max_lane;
        break;
    }
    return unsigned(valid ? j : lane);
}

// The source lane of v0.1.0, which skipped the mask to b[4:0].
unsigned v010_source(Mode mode, unsigned i, unsigned arg, unsigned width) {
    unsigned base = i & ~(width - 1);
    switch (mode) {
    case index_mode:
        return base | (arg & (width - 1));
    case butterfly:
        return (i ^ arg) < base + width ? (i ^ arg) : i;
    case up:
        return arg <= i - base ? i - arg : i;
    case down:
        return arg < base + width - i ? i + arg : i;
    }
    return i;
}

void shuffles() {
    Simulator sim;
    sim.launch(1, 32, [] {
        unsigned i = threadIdx.x;
        auto compare = [&](unsigned arg, unsigned width) {
            CHECK(shfl_sync(~0u, i, arg, width) == isa_source(index_mode, i, arg, width));
            CHECK(shfl_xor_sync(~0u, i, arg, width) == isa_source(butterfly, i, arg, width));
            CHECK(shfl_up_sync(~0u, i, arg, width) == isa_source(up, i, arg, width));
            CHECK(shfl_down_sync(~0u, i, arg, width) == isa_source(down, i, arg, width));
        };
        for (unsigned width = 1; width <= 32; width *= 2) {
            for (unsigned arg = 0; arg <= 100; ++arg)
                compare(arg, width);
            compare(0x80000001u, width);
            compare(~0u, width);
        }
        CHECK(shfl_xor_sync(~0u, uint64_t(i) << 40, 33) == uint64_t(i ^ 1) << 40);
    });
    // Witnesses at operand 33, and agreement of both versions below 32.
    CHECK(v010_source(butterfly, 1, 33, 32) == 1 && isa_source(butterfly, 1, 33, 32) == 0);
    CHECK(v010_source(up, 1, 33, 32) == 1 && isa_source(up, 1, 33, 32) == 0);
    CHECK(v010_source(down, 0, 33, 32) == 0 && isa_source(down, 0, 33, 32) == 1);
    CHECK(isa_source(butterfly, 16, 16, 16) == 0);
    for (unsigned width = 1; width <= 32; width *= 2)
        for (unsigned i = 0; i < 32; ++i)
            for (unsigned arg = 0; arg <= 100; ++arg)
                for (Mode mode : {index_mode, butterfly, up, down})
                    if (arg < 32 || mode == index_mode)
                        CHECK(v010_source(mode, i, arg, width) == isa_source(mode, i, arg, width));
}

// ---- 2. Masks on incomplete warps ----

void incomplete_warps() {
    for (auto order : schedules)
        for (unsigned n = 1; n <= 64; ++n) {
            Simulator sim;
            sim.set_schedule(order);
            auto live = [n] { return ~0u >> (32 - std::min(n - threadIdx.x / 32 * 32, 32u)); };
            sim.launch(1, n, [&] {
                CHECK(activemask() == live());
                CHECK(ballot_sync(activemask(), true) == live());
                CHECK(all_sync(activemask(), true) && !any_sync(activemask(), false));
                __syncwarp(activemask());
            });
            auto full = outcome([&] { sim.launch(1, n, [] { all_sync(~0u, true); }); });
            CHECK(full == (n % 32 ? missing_lane : ""));
            full = outcome([&] { sim.launch(1, n, [] { __syncwarp(); }); });
            CHECK(full == (n % 32 ? missing_lane : ""));
        }
}

// ---- 3. cp.async ----

struct Tiles {
    alignas(128) uint32_t first[8][4], second[8][4], shared[8][4];
    uint32_t seen[2] = {~0u, ~0u}; // Word 0 of row 0, as loaded by lane 0 of each warp.
    Tiles() {
        for (unsigned i = 0; i < 32; ++i) {
            first[i / 4][i % 4] = 100 + i;
            second[i / 4][i % 4] = 200 + i;
            shared[i / 4][i % 4] = 0;
        }
    }
    void issue(const uint32_t (&tile)[8][4]) {
        unsigned l = threadIdx.x % 32;
        if (l < 8)
            cp_async_cg_16(shared[l], tile[l]);
    }
    void load() {
        unsigned l = threadIdx.x % 32;
        uint32_t d[1];
        ldmatrix_sync_m8n8_x1_b16(d, shared[l % 8]);
        if (!l)
            seen[threadIdx.x / 32] = d[0];
    }
};
template <class Kernel> std::string two_warps(Schedule order, Kernel kernel) {
    Simulator sim;
    sim.set_schedule(order);
    return outcome([&] { sim.launch(1, 64, [&] { kernel(threadIdx.x / 32); }); });
}

void async_copies() {
    enum Barrier { none, warp, cta };
    for (auto order : schedules)
        for (unsigned writer : {0u, 1u})
            for (unsigned reader : {0u, 1u})
                for (Barrier barrier : {none, warp, cta}) {
                    Tiles t;
                    auto result = two_warps(order, [&](unsigned w) {
                        if (w == writer)
                            t.issue(t.first);
                        cp_async_commit_group();
                        cp_async_wait_group<0>();
                        if (barrier == warp)
                            __syncwarp();
                        if (barrier == cta)
                            __syncthreads();
                        if (w == reader)
                            t.load();
                    });
                    bool synced = barrier == cta || (barrier == warp && writer == reader);
                    // The detector records landed copies, not reads. A load that the schedule
                    // runs before the copies are issued returns old data without an error.
                    // __syncwarp sends the reading warp to the back of the queue.
                    bool reader_first = barrier == none && writer != reader &&
                                        ((order == Schedule::fifo && reader < writer) ||
                                         (order == Schedule::reverse && reader > writer));
                    if (synced) {
                        CHECK(result.empty() && t.seen[reader] == 100);
                    } else if (reader_first) {
                        CHECK(result.empty() && t.seen[reader] == 0);
                    } else
                        CHECK(result == no_barrier);
                }

    for (auto order : schedules) {
        // One committed group: wait_group(1) retires nothing, with or without a CTA barrier.
        for (bool commit : {false, true})
            for (bool barrier : {false, true}) {
                Tiles t;
                CHECK(two_warps(order, [&](unsigned w) {
                          if (!w)
                              t.issue(t.first);
                          if (commit)
                              cp_async_commit_group();
                          cp_async_wait_group(1);
                          if (barrier)
                              __syncthreads();
                          if (!w)
                              t.load();
                          cp_async_wait_all();
                      }) == in_flight);
                CHECK(t.shared[0][0] == 0);
            }
        // Two committed groups: wait_group(1) lands the older one.
        {
            Tiles t;
            alignas(16) uint32_t other[8][4]{};
            CHECK(two_warps(order, [&](unsigned w) {
                      if (!w)
                          t.issue(t.first);
                      cp_async_commit_group();
                      if (!w && threadIdx.x < 8)
                          cp_async_cg_16(other[threadIdx.x], t.second[threadIdx.x]);
                      cp_async_commit_group();
                      cp_async_wait_group(1);
                      __syncthreads();
                      t.load();
                      CHECK(other[0][0] == 0);
                      __syncthreads();
                      cp_async_wait_group<0>();
                  }).empty());
            CHECK(t.seen[0] == 100 && t.seen[1] == 100 && other[0][0] == 200);
        }
        // Warp 0 reads the first tile and stages the second one into the same rows. Warp 1 is
        // delayed by warp barriers and has not read yet.
        for (bool consumed : {false, true}) {
            Tiles t;
            auto result = two_warps(order, [&](unsigned w) {
                if (!w)
                    t.issue(t.first);
                cp_async_wait_all();
                __syncthreads();
                for (unsigned k = 0; w && k < 3; ++k)
                    __syncwarp();
                t.load();
                if (consumed)
                    __syncthreads();
                if (!w)
                    t.issue(t.second);
                cp_async_wait_all();
            });
            CHECK(result == (consumed ? "" : no_barrier));
            if (consumed)
                CHECK(t.seen[0] == 100 && t.seen[1] == 100 && t.shared[0][0] == 200);
        }
        // Two lanes write the same row.
        for (Barrier barrier : {none, warp}) {
            Tiles t;
            auto result = two_warps(order, [&](unsigned) {
                unsigned i = threadIdx.x;
                if (i == 0)
                    cp_async_cg_16(t.shared[0], t.first[0]);
                cp_async_wait_all();
                if (barrier == warp)
                    __syncwarp();
                if (i == 1)
                    cp_async_cg_16(t.shared[0], t.second[0]);
                cp_async_wait_all();
            });
            CHECK(result == (barrier == warp ? "" : overwrite));
        }
        CHECK(two_warps(order, [t = Tiles()](unsigned) mutable {
                  if (threadIdx.x < 2)
                      cp_async_cg_16(t.shared[0], t.first[0]);
                  __syncthreads();
                  cp_async_wait_all();
              }) == overlap);
    }
}

// ---- 4. Bank counters ----

void bank_counters() {
    alignas(128) static unsigned char memory[8 * 128]{};
    auto one_load = [&](auto row, unsigned conflicts, unsigned replays) {
        Simulator sim;
        sim.launch(1, 32, [&] {
            uint32_t d[1];
            ldmatrix_sync_m8n8_x1_b16(d, memory + row(threadIdx.x % 8));
        });
        CHECK(sim.stats().ldmatrix == 1);
        CHECK(sim.bank_conflicts() == conflicts && sim.wavefront_replays() == replays);
    };
    one_load([](unsigned r) { return 32 * r; }, 16, 1);
    one_load([](unsigned r) { return 64 * r; }, 24, 3);
    one_load([](unsigned r) { return 128 * r; }, 28, 7);
    for (unsigned h = 0; h < 2; ++h)
        one_load([h](unsigned r) { return 32 * r + 16 * (h ^ (r / 4 % 2)); }, 0, 0);
    for (unsigned c = 0; c < 4; ++c)
        one_load([c](unsigned r) { return 64 * r + 16 * (c ^ (r / 2 % 4)); }, 0, 0);
    // The wide loads run one wavefront per eight rows.
    Simulator sim;
    alignas(128) static unsigned char tall[32][32]{};
    sim.launch(1, 32, [&] {
        uint32_t d2[2], d4[4];
        ldmatrix_sync_m8n8_x2_b16(d2, tall[threadIdx.x]);
        ldmatrix_sync_m8n8_x4_trans_b16(d4, tall[threadIdx.x]);
    });
    CHECK(sim.bank_conflicts() == 16 * 6 && sim.wavefront_replays() == 6);
}

// ---- 5. Pointer guard ----

void pointer_guard() {
    alignas(128) static unsigned char memory[256]{};
    auto probe = [&](const void* base, const void* ptr, size_t bytes) {
        Simulator sim;
        return outcome([&] { sim.launch(1, 32, [&] { check_warp_smem_access(base, ptr, bytes); }); });
    };
    const char* const rejected = "null, out-of-range or misaligned shared pointer";
    for (unsigned base = 0; base <= 32; base += 4)
        for (unsigned ptr = 0; ptr < 64; ++ptr)
            for (size_t bytes : {1, 2, 4, 8, 16})
                CHECK(probe(memory + base, memory + ptr, bytes) ==
                      (ptr < base || ptr % bytes ? rejected : ""));
    for (size_t bytes : {0, 3, 5, 12, 32})
        CHECK(probe(memory, memory, bytes) == "access width");
    CHECK(probe(nullptr, memory, 4) == rejected && probe(memory, nullptr, 4) == rejected);
    // Offsets that v0.1.0 computed without this guard.
    CHECK(uint64_t(16) - uint64_t(32) == ~uint64_t(0) - 15);
    CHECK((18 - 16) / 4 == 0 && (18 - 16 + 4 - 1) / 4 == 1);
}

// ---- 6. mma.sync ----

// Pack from matrix coordinates, so that the reference product never reads a fragment.
template <unsigned K, unsigned Bits, class Code, unsigned R>
void pack(uint32_t (&a)[2 * R], uint32_t (&b)[R], Code code) {
    constexpr unsigned per_word = 32 / Bits;
    static_assert(K == 4 * per_word * R);
    unsigned lane = threadIdx.x;
    for (unsigned r = 0; r < R; ++r)
        for (unsigned p = 0; p < per_word; ++p) {
            unsigned k = per_word * (4 * r + lane % 4) + p;
            a[2 * r] |= code(0, lane / 4, k) << (Bits * p);
            a[2 * r + 1] |= code(0, lane / 4 + 8, k) << (Bits * p);
            b[r] |= code(1, lane / 4, k) << (Bits * p);
        }
}
unsigned hash(unsigned side, unsigned i, unsigned k) {
    unsigned x = (side * 7919 + i * 104729 + k * 1299709 + 17) * 2654435761u;
    return x ^ (x >> 15);
}
template <unsigned K, unsigned Bits, class Op>
void integer_mma(bool signed_a, bool signed_b, bool saturate, bool extreme, Op op) {
    constexpr unsigned R = K * Bits / 128;
    constexpr uint32_t top = 1u << (Bits - 1), all = 2 * top - 1;
    auto code = [&](unsigned side, unsigned i, unsigned k) -> uint32_t {
        if (extreme) // The largest magnitude of either type.
            return (side ? signed_b : signed_a) ? top : all;
        return hash(side, i, k) & all;
    };
    auto value = [&](unsigned side, unsigned i, unsigned k) {
        int x = int(code(side, i, k));
        return (side ? signed_b : signed_a) && x >= int(top) ? x - int(2 * top) : x;
    };
    Simulator sim;
    sim.launch(1, 32, [&] {
        const int32_t initial[4] = {0, -12345, INT32_MAX, INT32_MIN};
        uint32_t a[2 * R]{}, b[R]{}, d[4];
        std::memcpy(d, initial, sizeof d);
        pack<K, Bits>(a, b, code);
        op(d, a, b, d); // C and D alias.
        for (unsigned j = 0; j < 4; ++j) {
            unsigned m = threadIdx.x / 4 + 8 * (j / 2), n = 2 * (threadIdx.x % 4) + j % 2;
            std::int64_t sum = initial[j];
            for (unsigned k = 0; k < K; ++k)
                sum += value(0, m, k) * value(1, n, k);
            if (saturate)
                sum = std::clamp<std::int64_t>(sum, INT32_MIN, INT32_MAX);
            CHECK(d[j] == uint32_t(sum));
        }
    });
    CHECK(sim.stats().mma == 1);
}
struct Format {
    uint32_t one, minus_one, half;
    float smallest;
};
template <unsigned K, class Op> void float_mma(Format x, Format y, Op op) {
    auto pick = [](unsigned side, unsigned i, unsigned k) { return hash(side, i, k) % 5; };
    auto code = [&](unsigned side, unsigned i, unsigned k) {
        const Format& f = side ? y : x;
        const uint32_t codes[] = {0, f.one, f.minus_one, f.half, 1};
        return codes[pick(side, i, k)];
    };
    auto value = [&](unsigned side, unsigned i, unsigned k) {
        const float values[] = {0, 1, -1, 0.5f, side ? y.smallest : x.smallest};
        return values[pick(side, i, k)];
    };
    Simulator sim;
    sim.launch(1, 32, [&] {
        uint32_t a[4]{}, b[2]{};
        float c[4] = {0, 1.5f, -2, 1024}, d[4];
        pack<K, 256 / K>(a, b, code);
        op(d, a, b, c);
        for (unsigned j = 0; j < 4; ++j) {
            unsigned m = threadIdx.x / 4 + 8 * (j / 2), n = 2 * (threadIdx.x % 4) + j % 2;
            float sum = c[j];
            for (unsigned k = 0; k < K; ++k)
                sum = std::fma(value(0, m, k), value(1, n, k), sum);
            CHECK(std::memcmp(&d[j], &sum, 4) == 0);
        }
    });
}
#define INTEGER(K, BITS, A, B, SA, SB)                                                             \
    for (bool extreme : {false, true}) {                                                           \
        integer_mma<K, BITS>(SA, SB, false, extreme,                                               \
                             mma_sync_m16n8k##K##_row_col_s32_##A##_##B##_s32);                    \
        integer_mma<K, BITS>(SA, SB, true, extreme,                                                \
                             mma_sync_m16n8k##K##_row_col_s32_##A##_##B##_s32_satfinite);          \
    }
#define FLOATING(K, A, B)                                                                          \
    float_mma<K>(A, B, [](auto& d, auto& a, auto& b, auto& c) {                                    \
        mma_sync_m16n8k##K##_row_col_f32_##A##_##B##_f32(d, a, b, c);                              \
    })

void tensor_core() {
    INTEGER(16, 8, s8, s8, true, true)
    INTEGER(16, 8, s8, u8, true, false)
    INTEGER(16, 8, u8, s8, false, true)
    INTEGER(16, 8, u8, u8, false, false)
    INTEGER(32, 8, s8, s8, true, true)
    INTEGER(32, 8, s8, u8, true, false)
    INTEGER(32, 8, u8, s8, false, true)
    INTEGER(32, 8, u8, u8, false, false)
    INTEGER(64, 4, s4, s4, true, true)
    INTEGER(64, 4, s4, u4, true, false)
    INTEGER(64, 4, u4, s4, false, true)
    INTEGER(64, 4, u4, u4, false, false)
    const Format f16{0x3c00, 0xbc00, 0x3800, 0x1p-24f}, bf16{0x3f80, 0xbf80, 0x3f00, 0x1p-133f};
    const Format e4m3{0x38, 0xb8, 0x30, 0x1p-9f}, e5m2{0x3c, 0xbc, 0x38, 0x1p-16f};
    FLOATING(16, f16, f16);
    FLOATING(16, bf16, bf16);
    FLOATING(32, e4m3, e4m3);
    FLOATING(32, e4m3, e5m2);
    FLOATING(32, e5m2, e4m3);
    FLOATING(32, e5m2, e5m2);
}

// ---- 7. Decoders and packed arithmetic ----

// Integer transcription of decodeBits in PtxSim/ArithVerify.lean.
uint32_t decode_bits(unsigned E, unsigned M, bool finite, uint32_t x) {
    uint32_t max_exp = (1u << E) - 1, bias = max_exp / 2;
    uint32_t sign = (x >> (E + M)) << 31, mant = x & ((1u << M) - 1), exp = (x >> M) & max_exp;
    if (exp == max_exp && (!finite || mant == (1u << M) - 1))
        return sign | 0x7f800000u | (mant << (23 - M));
    if (exp)
        return sign | ((exp + 127 - bias) << 23) | (mant << (23 - M));
    if (!mant)
        return sign;
    unsigned k = 0;
    while (mant >> (k + 1))
        ++k;
    return sign | ((127 - bias - M + 1 + k) << 23) | ((mant - (1u << k)) << (23 - k));
}
uint32_t word(float x) {
    return detail::bits<uint32_t>(x);
}
template <uint8_t Table> void lop3_table() {
    for (unsigned index = 0; index < 8; ++index) {
        uint32_t a = index & 4 ? ~0u : 0, b = index & 2 ? ~0u : 0, c = index & 1 ? ~0u : 0;
        CHECK(lop3_b32<Table>(a, b, c) == ((Table >> index) & 1 ? ~0u : 0));
    }
}
template <unsigned... Table> void lop3_tables(std::integer_sequence<unsigned, Table...>) {
    (lop3_table<uint8_t(Table)>(), ...);
}

void decoders_and_words() {
    for (uint32_t x = 0; x < 65536; ++x) {
        CHECK(word(fp16_to_f32(uint16_t(x))) == decode_bits(5, 10, false, x));
        CHECK(word(bf16_to_f32(uint16_t(x))) == x << 16);
    }
    for (uint32_t x = 0; x < 256; ++x) {
        CHECK(word(e4m3fn_to_f32(uint8_t(x))) == decode_bits(4, 3, true, x));
        CHECK(word(e5m2_to_f32(uint8_t(x))) == decode_bits(5, 2, false, x));
        CHECK(std::isnan(e4m3fn_to_f32(uint8_t(x))) == ((x & 127) == 127));
        CHECK(!std::isinf(e4m3fn_to_f32(uint8_t(x))));
        CHECK(std::isinf(e5m2_to_f32(uint8_t(x))) == ((x & 127) == 124));
    }
    // One byte pair in every position, for all four signedness pairs.
    for (uint32_t x = 0; x < 256; ++x)
        for (uint32_t y = 0; y < 256; ++y) {
            int sx = int(x) - (x > 127 ? 256 : 0), sy = int(y) - (y > 127 ? 256 : 0);
            uint32_t a = x * 0x01010101u, b = y * 0x01010101u;
            CHECK(dp4a_s32_s32(a, b, 7) == 4 * sx * sy + 7);
            CHECK(dp4a_s32_u32(a, b, 7) == 4 * sx * int(y) + 7);
            CHECK(dp4a_u32_s32(a, b, 7) == 4 * int(x) * sy + 7);
            CHECK(dp4a_u32_u32(a, b, 7) == 4 * x * y + 7);
        }
    lop3_tables(std::make_integer_sequence<unsigned, 256>{});
    const uint32_t a = 0x89abcdefu, b = 0x13579bdfu, c = 0x0f1e2d3cu;
    CHECK(lop3_ca(a, b, c) == ((a & b) | (~a & c)) && lop3_b32<0x96>(a, b, c) == (a ^ b ^ c));
    for (unsigned s = 0; s <= 100; ++s) {
        unsigned t = s % 32;
        CHECK(funnelshift_l(a, b, s) == (t ? (b << t) | (a >> (32 - t)) : b));
        CHECK(funnelshift_r(a, b, s) == (t ? (a >> t) | (b << (32 - t)) : a));
    }
}

int main() {
    const struct {
        const char* name;
        void (*run)();
    } groups[] = {
        {"shuffles", shuffles},           {"incomplete_warps", incomplete_warps},
        {"async_copies", async_copies},   {"bank_counters", bank_counters},
        {"pointer_guard", pointer_guard}, {"tensor_core", tensor_core},
        {"decoders_and_words", decoders_and_words},
    };
    for (auto& group : groups) {
        unsigned long long before = checks;
        group.run();
        std::printf("%-20s %8llu checks passed\n", group.name, checks - before);
    }
    std::printf("ptx-sim %s: %llu checks passed\n", PTX_SIM_VERSION, checks);
}
