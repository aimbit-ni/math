// SPDX-License-Identifier: MIT
#pragma once

// Runtime GGUF LoRA adapter loader and strict validator (`--lora <path>[:<scale>]`).
//
// Reads standard GGUF v2/v3 LoRA adapter files (`general.type == "adapter"`,
// `adapter.type == "lora"`, `adapter.lora.alpha`, `<base_name>.lora_a` and
// `<base_name>.lora_b` tensors in F32, F16, or BF16) without external tensor
// libraries or GPU runtime headers. Every count, offset, dimension, and scalar
// is bounds-checked before allocation, and every weight element is verified
// finite (no NaN or Inf).

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <limits>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace tundra::core {

inline constexpr int32_t kMaxLoraRank = 256;

enum class LoraDType : uint32_t {
    F32 = 0u,
    F16 = 1u,
    BF16 = 30u,
};

inline constexpr std::size_t lora_dtype_bytes(LoraDType dt) noexcept {
    switch (dt) {
        case LoraDType::F32: return 4u;
        case LoraDType::F16: return 2u;
        case LoraDType::BF16: return 2u;
    }
    return 0u;
}

inline constexpr const char* lora_dtype_name(LoraDType dt) noexcept {
    switch (dt) {
        case LoraDType::F32: return "F32";
        case LoraDType::F16: return "F16";
        case LoraDType::BF16: return "BF16";
    }
    return "unknown";
}

inline constexpr bool parse_lora_dtype(uint32_t raw, LoraDType& out) noexcept {
    switch (raw) {
        case 0u: out = LoraDType::F32; return true;
        case 1u: out = LoraDType::F16; return true;
        case 30u: out = LoraDType::BF16; return true;
        default: return false;
    }
}

enum class LoraTarget : uint8_t {
    // Attention / QSA dense projections
    AttnQ = 0,          // blk.<L>.attn_q.weight
    AttnK = 1,          // blk.<L>.attn_k.weight
    AttnV = 2,          // blk.<L>.attn_v.weight
    AttnOutput = 3,     // blk.<L>.attn_output.weight
    IdxQProj = 4,       // blk.<L>.indexer.q_proj.weight
    IdxKProj = 5,       // blk.<L>.indexer.k_proj.weight

    // Gated DeltaNet (GDN) linear-attention projections
    GdnQkv = 6,         // blk.<L>.attn_qkv.weight
    GdnGate = 7,        // blk.<L>.attn_gate.weight
    GdnSsmAlpha = 8,    // blk.<L>.ssm_alpha.weight
    GdnSsmBeta = 9,     // blk.<L>.ssm_beta.weight
    GdnSsmOut = 10,     // blk.<L>.ssm_out.weight

    // Dense FFN projections
    FfnGate = 11,       // blk.<L>.ffn_gate.weight
    FfnUp = 12,         // blk.<L>.ffn_up.weight
    FfnDown = 13,       // blk.<L>.ffn_down.weight

    // MoE router and shared-expert dense projections
    MoeRouter = 14,     // blk.<L>.ffn_gate_inp.weight
    SharedGate = 15,    // blk.<L>.ffn_gate_shexp.weight
    SharedUp = 16,      // blk.<L>.ffn_up_shexp.weight
    SharedDown = 17,    // blk.<L>.ffn_down_shexp.weight
    SharedGateInp = 18, // blk.<L>.ffn_gate_inp_shexp.weight

    // Model output head (layer == -1)
    LmHead = 19,        // output.weight

    MoeGateExps = 20,
    MoeUpExps = 21,
    MoeDownExps = 22,
    Count = 23
};

inline constexpr std::size_t kLoraTargetCount = static_cast<std::size_t>(LoraTarget::Count);

inline constexpr const char* lora_target_name(LoraTarget target) noexcept {
    switch (target) {
        case LoraTarget::AttnQ: return "attn_q";
        case LoraTarget::AttnK: return "attn_k";
        case LoraTarget::AttnV: return "attn_v";
        case LoraTarget::AttnOutput: return "attn_output";
        case LoraTarget::IdxQProj: return "indexer.q_proj";
        case LoraTarget::IdxKProj: return "indexer.k_proj";
        case LoraTarget::GdnQkv: return "attn_qkv";
        case LoraTarget::GdnGate: return "attn_gate";
        case LoraTarget::GdnSsmAlpha: return "ssm_alpha";
        case LoraTarget::GdnSsmBeta: return "ssm_beta";
        case LoraTarget::GdnSsmOut: return "ssm_out";
        case LoraTarget::FfnGate: return "ffn_gate";
        case LoraTarget::FfnUp: return "ffn_up";
        case LoraTarget::FfnDown: return "ffn_down";
        case LoraTarget::MoeRouter: return "ffn_gate_inp";
        case LoraTarget::SharedGate: return "ffn_gate_shexp";
        case LoraTarget::SharedUp: return "ffn_up_shexp";
        case LoraTarget::SharedDown: return "ffn_down_shexp";
        case LoraTarget::SharedGateInp: return "ffn_gate_inp_shexp";
        case LoraTarget::LmHead: return "output";
        case LoraTarget::MoeGateExps: return "ffn_gate_exps";
        case LoraTarget::MoeUpExps: return "ffn_up_exps";
        case LoraTarget::MoeDownExps: return "ffn_down_exps";
        case LoraTarget::Count: break;
    }
    return "unknown";
}

inline constexpr bool is_lora_expert(LoraTarget t) noexcept {
    return t == LoraTarget::MoeGateExps || t == LoraTarget::MoeUpExps || t == LoraTarget::MoeDownExps;
}

// IEEE-754 bitwise finiteness, all-zero payload check, and host conversion helpers (immune to -ffast-math).
inline constexpr bool lora_f32_bits_finite(uint32_t bits) noexcept {
    return ((bits >> 23) & 0xFFu) != 0xFFu;
}

inline constexpr bool lora_f16_bits_finite(uint16_t bits) noexcept {
    return ((bits >> 10) & 0x1Fu) != 0x1Fu;
}

inline constexpr bool lora_bf16_bits_finite(uint16_t bits) noexcept {
    return ((bits >> 7) & 0xFFu) != 0xFFu;
}

inline bool is_lora_payload_all_zero(const uint8_t* data, std::size_t size, LoraDType dt) noexcept {
    const std::size_t elem_bytes = lora_dtype_bytes(dt);
    if (elem_bytes == 0u || !size || (size % elem_bytes) != 0u) return false;
    const std::size_t count = size / elem_bytes;
    if (dt == LoraDType::F32) {
        for (std::size_t i = 0; i < count; ++i) {
            uint32_t bits = 0;
            std::memcpy(&bits, data + i * 4u, 4u);
            if ((bits & 0x7FFFFFFFu) != 0u) return false;
        }
        return true;
    }
    for (std::size_t i = 0; i < count; ++i) {
        uint16_t bits = 0;
        std::memcpy(&bits, data + i * 2u, 2u);
        if ((bits & 0x7FFFu) != 0u) return false;
    }
    return true;
}

inline bool is_lora_payload_all_zero(const std::vector<uint8_t>& bytes, LoraDType dt) noexcept {
    return is_lora_payload_all_zero(bytes.data(), bytes.size(), dt);
}

inline float lora_bf16_to_f32(uint16_t bits) noexcept {
    const uint32_t u = static_cast<uint32_t>(bits) << 16;
    float out = 0.0f;
    std::memcpy(&out, &u, sizeof(out));
    return out;
}

inline uint16_t lora_f32_to_bf16(float value) noexcept {
    uint32_t u = 0;
    std::memcpy(&u, &value, sizeof(u));
    if ((u & 0x7F800000u) == 0x7F800000u) {
        if ((u & 0x007FFFFFu) != 0u) return static_cast<uint16_t>((u >> 16) | 0x0040u);
        return static_cast<uint16_t>(u >> 16);
    }
    const uint32_t lsb = (u >> 16) & 1u;
    u += 0x7FFFu + lsb;
    return static_cast<uint16_t>(u >> 16);
}

inline float lora_f16_to_f32(uint16_t bits) noexcept {
    const uint32_t sign = static_cast<uint32_t>(bits & 0x8000u) << 16;
    const uint32_t exp = (bits >> 10) & 0x1Fu;
    const uint32_t mant = bits & 0x03FFu;
    uint32_t u = 0;
    if (exp == 0u) {
        if (mant == 0u) {
            u = sign;
        } else {
            uint32_t m = mant;
            uint32_t e = 127u - 14u;
            while ((m & 0x0400u) == 0u) {
                m <<= 1;
                --e;
            }
            m &= 0x03FFu;
            u = sign | (e << 23) | (m << 13);
        }
    } else if (exp == 0x1Fu) {
        u = sign | 0x7F800000u | (mant << 13);
    } else {
        u = sign | ((exp + (127u - 15u)) << 23) | (mant << 13);
    }
    float out = 0.0f;
    std::memcpy(&out, &u, sizeof(out));
    return out;
}

inline uint16_t lora_f32_to_f16(float value) noexcept {
    uint32_t u = 0;
    std::memcpy(&u, &value, sizeof(u));
    const uint16_t sign = static_cast<uint16_t>((u >> 16) & 0x8000u);
    const uint32_t exp = (u >> 23) & 0xFFu;
    const uint32_t mant = u & 0x007FFFFFu;
    if (exp == 0xFFu) {
        if (mant != 0u) return static_cast<uint16_t>(sign | 0x7E00u);
        return static_cast<uint16_t>(sign | 0x7C00u);
    }
    const int32_t new_exp = static_cast<int32_t>(exp) - 127 + 15;
    if (new_exp >= 31) return static_cast<uint16_t>(sign | 0x7C00u);
    if (new_exp <= 0) {
        if (new_exp < -10) return sign;
        const uint32_t m = mant | 0x00800000u;
        const int32_t shift = 14 - new_exp;
        const uint32_t half_bit = 1u << (shift - 1);
        const uint32_t mask = (1u << shift) - 1u;
        uint32_t sub = m >> shift;
        const uint32_t rem = m & mask;
        if (rem > half_bit || (rem == half_bit && (sub & 1u) != 0u)) ++sub;
        return static_cast<uint16_t>(sign | sub);
    }
    uint32_t rounded = mant;
    const uint32_t rem = rounded & 0x1FFFu;
    rounded >>= 13;
    if (rem > 0x1000u || (rem == 0x1000u && (rounded & 1u) != 0u)) {
        ++rounded;
        if (rounded == 0x0400u) {
            rounded = 0u;
            if (new_exp + 1 >= 31) return static_cast<uint16_t>(sign | 0x7C00u);
            return static_cast<uint16_t>(sign | (static_cast<uint16_t>(new_exp + 1) << 10));
        }
    }
    return static_cast<uint16_t>(sign | (static_cast<uint16_t>(new_exp) << 10) | static_cast<uint16_t>(rounded));
}

struct LoraTargetShape {
    int32_t layer = -1;
    LoraTarget target = LoraTarget::Count;
    int64_t n_in = 0;
    int64_t n_out = 0;
};

struct LoraModelSchema {
    int32_t n_layers = 0;
    int32_t n_mtp_layers = 0;
    int32_t n_experts = 0;
    std::vector<std::string> accepted_architectures;
    std::unordered_map<std::string, LoraTargetShape> targets;

    void add_target(std::string canonical_name, int32_t layer, LoraTarget target, int64_t n_in, int64_t n_out) {
        targets[std::move(canonical_name)] = LoraTargetShape{layer, target, n_in, n_out};
    }

    void add_layer_target(int32_t layer, const char* suffix, LoraTarget target, int64_t n_in, int64_t n_out) {
        add_target("blk." + std::to_string(layer) + "." + suffix, layer, target, n_in, n_out);
    }
};

struct LoraPairData {
    std::string base_name;
    int32_t layer = -1;
    LoraTarget target = LoraTarget::Count;
    int32_t n_in = 0;
    int32_t n_out = 0;
    int32_t rank = 0;
    int32_t n_experts = 0; // zero for 2D matrices
    float alpha_override = 0.0f;
    LoraDType a_type = LoraDType::F32;
    LoraDType b_type = LoraDType::F32;
    std::vector<uint8_t> a_bytes;
    std::vector<uint8_t> b_bytes;
};

// Only experts with both factors non-zero contribute. An empty intersection
// must not select the split expert path, even if neither tensor is all zero.
inline std::vector<int32_t> lora_active_slices(const LoraPairData& p) {
    const int count = (std::max)(1, p.n_experts);
    const auto a = p.a_bytes.size() / count, b = p.b_bytes.size() / count;
    std::vector<int32_t> active;
    for (int e = 0; e < count; ++e) {
        if (!is_lora_payload_all_zero(p.a_bytes.data() + e * a, a, p.a_type) &&
            !is_lora_payload_all_zero(p.b_bytes.data() + e * b, b, p.b_type)) active.push_back(e);
    }
    return active;
}

struct LoraAdapterData {
    std::string path;
    std::string name;
    std::string architecture;
    float alpha = 0.0f;
    float user_scale = 1.0f;
    int32_t max_rank = 0;
    uint64_t digest = 0;
    std::vector<LoraPairData> pairs;

    float effective_scale_for_rank(int32_t rank) const noexcept {
        if (user_scale == 0.0f || rank <= 0) return 0.0f;
        const double s = (static_cast<double>(alpha) / static_cast<double>(rank)) * static_cast<double>(user_scale);
        return static_cast<float>(s);
    }

    float pair_effective_scale(const LoraPairData& pair) const noexcept {
        if (pair.alpha_override == 0.0f) return effective_scale_for_rank(pair.rank);
        return static_cast<float>((static_cast<double>(pair.alpha_override) / pair.rank) * user_scale);
    }
};

namespace lora_detail {

inline constexpr uint32_t kGgufMagicLE = 0x46554747u; // "GGUF"
inline constexpr uint64_t kMaxLoraHeaderBytes = 64ULL << 20;
inline constexpr uint64_t kMaxLoraPayloadBytes = 16ULL << 30; // full routed adapters can exceed 2 GiB
inline constexpr uint64_t kMaxLoraKvCount = 65536ULL;
inline constexpr uint64_t kMaxLoraTensorCount = 65536ULL;

inline uint64_t fnv1a64(uint64_t h, const void* data, std::size_t n) noexcept {
    const auto* p = static_cast<const uint8_t*>(data);
    for (std::size_t i = 0; i < n; ++i) {
        h ^= static_cast<uint64_t>(p[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

inline bool mul_u64_overflow(uint64_t a, uint64_t b, uint64_t& out) noexcept {
    if (a != 0ULL && b > (std::numeric_limits<uint64_t>::max)() / a) return true;
    out = a * b;
    return false;
}

inline bool printable_ascii_name(std::string_view text) noexcept {
    if (text.empty()) return false;
    for (char c : text) {
        const auto u = static_cast<unsigned char>(c);
        if (u < 0x20u || u == 0x7Fu) return false;
    }
    return true;
}

class LoraByteReader {
public:
    virtual ~LoraByteReader() = default;
    virtual uint64_t size() const noexcept = 0;
    virtual uint64_t tell() const noexcept = 0;
    virtual bool seek(uint64_t pos) = 0;
    virtual bool read_bytes(void* dst, std::size_t n) = 0;

    uint64_t remaining() const noexcept {
        const uint64_t pos = tell();
        const uint64_t sz = size();
        return pos <= sz ? (sz - pos) : 0ULL;
    }

    uint64_t remaining_header_budget() const noexcept {
        const uint64_t pos = tell();
        if (pos > kMaxLoraHeaderBytes) return 0ULL;
        const uint64_t budget = kMaxLoraHeaderBytes - pos;
        const uint64_t rem = remaining();
        return budget < rem ? budget : rem;
    }

    template <typename T>
    bool read_le(T& out) {
        if (sizeof(T) > remaining_header_budget()) return false;
        uint8_t raw[sizeof(T)] = {};
        if (!read_bytes(raw, sizeof(T))) return false;
        uint64_t bits = 0;
        for (std::size_t i = 0; i < sizeof(T); ++i) {
            bits |= static_cast<uint64_t>(raw[i]) << (8u * i);
        }
        out = static_cast<T>(bits);
        return true;
    }

    bool read_f32(float& out) {
        uint32_t bits = 0;
        if (!read_le(bits)) return false;
        std::memcpy(&out, &bits, sizeof(out));
        return true;
    }

    bool read_f64(double& out) {
        uint64_t bits = 0;
        if (!read_le(bits)) return false;
        std::memcpy(&out, &bits, sizeof(out));
        return true;
    }

    bool read_string(std::string& out, uint64_t max_len) {
        uint64_t len = 0;
        if (!read_le(len) || len > max_len || len > remaining_header_budget()) return false;
        out.assign(static_cast<std::size_t>(len), '\0');
        return len == 0ULL || read_bytes(out.data(), static_cast<std::size_t>(len));
    }

    bool skip_bytes(uint64_t n) {
        if (n > remaining_header_budget()) return false;
        return seek(tell() + n);
    }

    bool skip_gguf_value(uint32_t vtype, int depth = 0) {
        if (depth > 4 || tell() > kMaxLoraHeaderBytes) return false;
        switch (vtype) {
            case 0u:
            case 1u: {
                uint8_t v = 0;
                return read_le(v);
            }
            case 7u: {
                uint8_t v = 0;
                return read_le(v) && v <= 1u;
            }
            case 2u:
            case 3u: {
                uint16_t v = 0;
                return read_le(v);
            }
            case 4u:
            case 5u:
            case 6u: {
                uint32_t v = 0;
                return read_le(v);
            }
            case 10u:
            case 11u:
            case 12u: {
                uint64_t v = 0;
                return read_le(v);
            }
            case 8u: {
                uint64_t len = 0;
                if (!read_le(len) || len > (32ULL << 20)) return false;
                return skip_bytes(len);
            }
            case 9u: {
                uint32_t elem_type = 0;
                uint64_t count = 0;
                if (!read_le(elem_type) || elem_type == 9u || elem_type > 12u || !read_le(count)) return false;
                if (elem_type == 8u) {
                    if (count > remaining_header_budget() / 8ULL) return false;
                    for (uint64_t i = 0; i < count; ++i) {
                        uint64_t slen = 0;
                        if (!read_le(slen) || slen > (32ULL << 20) || !skip_bytes(slen)) return false;
                    }
                    return true;
                }
                uint64_t elem_sz = 0;
                switch (elem_type) {
                    case 0u: case 1u: case 7u: elem_sz = 1ULL; break;
                    case 2u: case 3u: elem_sz = 2ULL; break;
                    case 4u: case 5u: case 6u: elem_sz = 4ULL; break;
                    case 10u: case 11u: case 12u: elem_sz = 8ULL; break;
                    default: return false;
                }
                if (elem_type == 7u) {
                    if (count > remaining_header_budget()) return false;
                    for (uint64_t i = 0; i < count; ++i) {
                        uint8_t b = 0;
                        if (!read_le(b) || b > 1u) return false;
                    }
                    return true;
                }
                uint64_t bytes = 0;
                if (mul_u64_overflow(count, elem_sz, bytes)) return false;
                return skip_bytes(bytes);
            }
            default:
                return false;
        }
    }
};

class MemoryLoraByteReader final : public LoraByteReader {
public:
    MemoryLoraByteReader(const void* data, std::size_t size)
        : data_(static_cast<const uint8_t*>(data)), size_(static_cast<uint64_t>(size)) {}

    uint64_t size() const noexcept override { return size_; }
    uint64_t tell() const noexcept override { return pos_; }

    bool seek(uint64_t pos) override {
        if (pos > size_) return false;
        pos_ = pos;
        return true;
    }

    bool read_bytes(void* dst, std::size_t n) override {
        if (static_cast<uint64_t>(n) > remaining()) return false;
        if (n > 0u) std::memcpy(dst, data_ + pos_, n);
        pos_ += static_cast<uint64_t>(n);
        return true;
    }

private:
    const uint8_t* data_ = nullptr;
    uint64_t size_ = 0;
    uint64_t pos_ = 0;
};

class FileLoraByteReader final : public LoraByteReader {
public:
    explicit FileLoraByteReader(const std::string& path) : f_(path, std::ios::binary) {
        if (!f_.is_open()) return;
        f_.seekg(0, std::ios::end);
        const std::streampos end_pos = f_.tellg();
        if (end_pos >= 0) {
            size_ = static_cast<uint64_t>(end_pos);
            open_ok_ = true;
        }
        f_.seekg(0, std::ios::beg);
    }

    bool ok() const noexcept { return open_ok_; }
    uint64_t size() const noexcept override { return size_; }
    uint64_t tell() const noexcept override { return pos_; }

    bool seek(uint64_t pos) override {
        if (!open_ok_ || pos > size_) return false;
        f_.clear();
        f_.seekg(static_cast<std::streamoff>(pos), std::ios::beg);
        if (!f_) return false;
        pos_ = pos;
        return true;
    }

    bool read_bytes(void* dst, std::size_t n) override {
        if (!open_ok_ || static_cast<uint64_t>(n) > remaining()) return false;
        if (n == 0u) return true;
        if (!f_.read(static_cast<char*>(dst), static_cast<std::streamsize>(n))) return false;
        if (static_cast<std::size_t>(f_.gcount()) != n) return false;
        pos_ += static_cast<uint64_t>(n);
        return true;
    }

private:
    std::ifstream f_;
    uint64_t size_ = 0;
    uint64_t pos_ = 0;
    bool open_ok_ = false;
};

inline bool parse_blk_layer_prefix(std::string_view base_name, int32_t& layer_out) noexcept {
    if (base_name.size() <= 5 || base_name.rfind("blk.", 0) != 0) return false;
    const std::size_t dot = base_name.find('.', 4);
    if (dot == std::string_view::npos || dot == 4 || dot > 13) return false;
    const std::string_view digits = base_name.substr(4, dot - 4);
    if (digits.size() > 1 && digits[0] == '0') return false;
    long long v = 0;
    for (char c : digits) {
        if (c < '0' || c > '9') return false;
        v = v * 10 + (c - '0');
    }
    if (v < 0 || v > static_cast<long long>((std::numeric_limits<int32_t>::max)())) return false;
    layer_out = static_cast<int32_t>(v);
    return true;
}

inline bool is_moe_expert_tensor_name(std::string_view base_name) noexcept {
    return base_name.find("ffn_gate_exps") != std::string_view::npos ||
           base_name.find("ffn_up_exps") != std::string_view::npos ||
           base_name.find("ffn_down_exps") != std::string_view::npos ||
           base_name.find("_exps.") != std::string_view::npos ||
           (base_name.size() >= 5 && base_name.substr(base_name.size() - 5) == "_exps");
}

inline bool verify_payload_finite(const std::vector<uint8_t>& bytes,
                                  LoraDType dt,
                                  const std::string& label,
                                  const std::string& tensor_name,
                                  std::string& err) {
    const std::size_t elem_bytes = lora_dtype_bytes(dt);
    if (elem_bytes == 0u || (bytes.size() % elem_bytes) != 0u) {
        err = label + ": internal byte-size mismatch on tensor '" + tensor_name + "'";
        return false;
    }
    const std::size_t count = bytes.size() / elem_bytes;
    if (dt == LoraDType::F32) {
        for (std::size_t i = 0; i < count; ++i) {
            uint32_t bits = 0;
            std::memcpy(&bits, bytes.data() + i * 4u, 4u);
            if (!lora_f32_bits_finite(bits)) {
                err = label + ": tensor '" + tensor_name + "' contains NaN or Inf at element " + std::to_string(i);
                return false;
            }
        }
        return true;
    }
    if (dt == LoraDType::F16) {
        for (std::size_t i = 0; i < count; ++i) {
            uint16_t bits = 0;
            std::memcpy(&bits, bytes.data() + i * 2u, 2u);
            if (!lora_f16_bits_finite(bits)) {
                err = label + ": tensor '" + tensor_name + "' contains F16 NaN or Inf at element " + std::to_string(i);
                return false;
            }
        }
        return true;
    }
    for (std::size_t i = 0; i < count; ++i) {
        uint16_t bits = 0;
        std::memcpy(&bits, bytes.data() + i * 2u, 2u);
        if (!lora_bf16_bits_finite(bits)) {
            err = label + ": tensor '" + tensor_name + "' contains BF16 NaN or Inf at element " + std::to_string(i);
            return false;
        }
    }
    return true;
}

inline bool load_lora_gguf_reader(LoraByteReader& r,
                                  const std::string& label,
                                  float user_scale,
                                  const LoraModelSchema& schema,
                                  LoraAdapterData& out,
                                  std::string& err) {
    out = LoraAdapterData{};
    out.path = label;
    out.user_scale = user_scale;

    if (!std::isfinite(user_scale)) {
        err = label + ": non-finite LoRA scale";
        return false;
    }
    if (schema.n_layers <= 0 || schema.targets.empty()) {
        err = label + ": invalid target model LoRA schema";
        return false;
    }
    if (r.size() < 24ULL) {
        err = label + ": file is too small to be a GGUF LoRA adapter";
        return false;
    }

    uint32_t magic = 0;
    if (!r.read_le(magic) || magic != kGgufMagicLE) {
        err = label + ": invalid GGUF magic (not a GGUF file)";
        return false;
    }
    uint32_t version = 0;
    if (!r.read_le(version)) {
        err = label + ": truncated GGUF version";
        return false;
    }
    if (version != 2u && version != 3u) {
        const uint32_t swapped = ((version & 0xFFu) << 24) | ((version & 0xFF00u) << 8) |
                                 ((version >> 8) & 0xFF00u) | (version >> 24);
        if (swapped >= 1u && swapped <= 3u) {
            err = label + ": big-endian GGUF files are not supported";
            return false;
        }
        err = label + ": unsupported GGUF version " + std::to_string(version) + " (expected 2 or 3)";
        return false;
    }

    uint64_t n_tensors = 0;
    uint64_t n_kv = 0;
    if (!r.read_le(n_tensors) || !r.read_le(n_kv)) {
        err = label + ": truncated GGUF counts";
        return false;
    }
    if (n_tensors == 0ULL || n_tensors > kMaxLoraTensorCount) {
        err = label + ": invalid GGUF LoRA tensor count " + std::to_string(n_tensors);
        return false;
    }
    if (n_kv == 0ULL || n_kv > kMaxLoraKvCount) {
        err = label + ": invalid GGUF metadata count " + std::to_string(n_kv);
        return false;
    }
    const uint64_t rem_after_hdr = r.remaining();
    if (n_kv > rem_after_hdr / 14ULL || n_tensors > rem_after_hdr / 25ULL ||
        (n_kv * 14ULL + n_tensors * 25ULL) > rem_after_hdr) {
        err = label + ": GGUF header declares more entries than the file can hold";
        return false;
    }

    uint64_t alignment = 32ULL;
    std::string general_type;
    std::string adapter_type;
    bool has_general_type = false;
    bool has_adapter_type = false;
    bool has_architecture = false;
    bool has_alpha = false;
    double alpha_f64 = 0.0;
    std::unordered_map<std::string, float> overrides;
    std::unordered_set<std::string> seen_keys;

    for (uint64_t i = 0; i < n_kv; ++i) {
        if (r.tell() > kMaxLoraHeaderBytes) {
            err = label + ": GGUF metadata exceeds header size limit";
            return false;
        }
        std::string key;
        uint32_t vtype = 0;
        if (!r.read_string(key, 1024ULL) || !printable_ascii_name(key) || !r.read_le(vtype)) {
            err = label + ": malformed or truncated GGUF metadata entry";
            return false;
        }
        if (!seen_keys.insert(key).second) {
            err = label + ": duplicate GGUF metadata key '" + key + "'";
            return false;
        }

        if (key == "general.type") {
            if (vtype != 8u || !r.read_string(general_type, 128ULL)) {
                err = label + ": general.type must be a string";
                return false;
            }
            has_general_type = true;
        } else if (key == "adapter.type") {
            if (vtype != 8u || !r.read_string(adapter_type, 128ULL)) {
                err = label + ": adapter.type must be a string";
                return false;
            }
            has_adapter_type = true;
        } else if (key == "general.architecture") {
            if (vtype != 8u || !r.read_string(out.architecture, 256ULL)) {
                err = label + ": general.architecture must be a string";
                return false;
            }
            has_architecture = true;
        } else if (key == "general.name") {
            if (vtype != 8u || !r.read_string(out.name, 512ULL)) {
                err = label + ": general.name must be a string";
                return false;
            }
        } else if (key == "general.alignment") {
            uint64_t al = 0;
            if (vtype == 4u) {
                uint32_t v = 0;
                if (!r.read_le(v)) { err = label + ": truncated general.alignment"; return false; }
                al = v;
            } else if (vtype == 5u) {
                int32_t v = 0;
                if (!r.read_le(v) || v <= 0) { err = label + ": invalid general.alignment"; return false; }
                al = static_cast<uint64_t>(v);
            } else if (vtype == 10u) {
                if (!r.read_le(al)) { err = label + ": truncated general.alignment"; return false; }
            } else {
                err = label + ": general.alignment must be a positive integer";
                return false;
            }
            if (al == 0ULL || al > 4096ULL || (al & (al - 1ULL)) != 0ULL) {
                err = label + ": general.alignment must be a power of two in [1, 4096]";
                return false;
            }
            alignment = al;
        } else if (key == "adapter.lora.alpha" || key.rfind("adapter.lora.alpha.", 0) == 0 ||
                   (key.size() > 11 && key.compare(key.size() - 11, 11, ".lora_alpha") == 0)) {
            double value = 0.0;
            if (vtype == 6u) {
                float f = 0.0f;
                if (!r.read_f32(f)) { err = label + ": truncated adapter.lora.alpha"; return false; }
                value = static_cast<double>(f);
            } else if (vtype == 12u) {
                if (!r.read_f64(value)) { err = label + ": truncated adapter.lora.alpha"; return false; }
            } else if (vtype == 4u) {
                uint32_t v = 0;
                if (!r.read_le(v)) { err = label + ": truncated adapter.lora.alpha"; return false; }
                value = static_cast<double>(v);
            } else if (vtype == 5u) {
                int32_t v = 0;
                if (!r.read_le(v)) { err = label + ": truncated adapter.lora.alpha"; return false; }
                value = static_cast<double>(v);
            } else {
                err = label + ": adapter.lora.alpha must be a numeric scalar";
                return false;
            }
            if (key == "adapter.lora.alpha") {
                alpha_f64 = value;
                has_alpha = true;
            } else {
                std::string name = key.rfind("adapter.lora.alpha.", 0) == 0 ?
                    key.substr(19) : key.substr(0, key.size() - 11);
                if (!schema.targets.count(name)) name += ".weight";
                if (!(value > 0) || value > (std::numeric_limits<float>::max)() ||
                    !(static_cast<float>(value) > 0) || !overrides.emplace(name, static_cast<float>(value)).second) {
                    err = label + ": invalid or duplicate LoRA alpha override for " + name;
                    return false;
                }
            }
        } else {
            if (!r.skip_gguf_value(vtype)) {
                err = label + ": malformed GGUF metadata value for key '" + key + "'";
                return false;
            }
        }
    }

    if (!has_general_type || general_type != "adapter") {
        err = label + ": expected general.type == 'adapter', got '" +
              (has_general_type ? general_type : std::string("<missing>")) + "'";
        return false;
    }
    if (!has_adapter_type || adapter_type != "lora") {
        err = label + ": expected adapter.type == 'lora', got '" +
              (has_adapter_type ? adapter_type : std::string("<missing>")) + "'";
        return false;
    }
    if (!has_alpha || !std::isfinite(alpha_f64) || !(alpha_f64 > 0.0) ||
        alpha_f64 > static_cast<double>((std::numeric_limits<float>::max)())) {
        err = label + ": adapter.lora.alpha must be a finite positive float";
        return false;
    }
    const float alpha_f32 = static_cast<float>(alpha_f64);
    if (!std::isfinite(alpha_f32) || !(alpha_f32 > 0.0f)) {
        err = label + ": adapter.lora.alpha underflows or overflows float32";
        return false;
    }
    out.alpha = alpha_f32;

    if (has_architecture) {
        if (!printable_ascii_name(out.architecture)) {
            err = label + ": general.architecture must be a non-empty printable string";
            return false;
        }
        if (!schema.accepted_architectures.empty()) {
            const auto it = std::find(schema.accepted_architectures.begin(),
                                      schema.accepted_architectures.end(),
                                      out.architecture);
            if (it == schema.accepted_architectures.end()) {
                std::string expected;
                for (std::size_t i = 0; i < schema.accepted_architectures.size(); ++i) {
                    if (i > 0u) expected += ", ";
                    expected += schema.accepted_architectures[i];
                }
                err = label + ": architecture mismatch: adapter targets '" + out.architecture +
                      "', expected one of [" + expected + "]";
                return false;
            }
        }
    }

    struct RawHalf {
        bool present = false;
        std::string raw_name;
        uint32_t n_dims = 0;
        uint64_t dims[4] = {1ULL, 1ULL, 1ULL, 1ULL};
        LoraDType dtype = LoraDType::F32;
        uint64_t offset = 0;
        uint64_t byte_size = 0;
    };
    struct PendingPair {
        std::string canonical_base;
        LoraTargetShape target_shape;
        RawHalf a;
        RawHalf b;
    };

    std::unordered_set<std::string> seen_tensor_names;
    std::unordered_map<std::string, PendingPair> pending;
    pending.reserve(static_cast<std::size_t>((std::min)(n_tensors, uint64_t{4096})));

    for (uint64_t i = 0; i < n_tensors; ++i) {
        if (r.tell() > kMaxLoraHeaderBytes) {
            err = label + ": GGUF tensor table exceeds header size limit";
            return false;
        }
        std::string tname;
        uint32_t n_dims = 0;
        if (!r.read_string(tname, 512ULL) || !printable_ascii_name(tname) || !r.read_le(n_dims)) {
            err = label + ": malformed or truncated GGUF tensor descriptor";
            return false;
        }
        if (!seen_tensor_names.insert(tname).second) {
            err = label + ": duplicate tensor name '" + tname + "'";
            return false;
        }
        if (n_dims == 0u || n_dims > 4u) {
            err = label + ": tensor '" + tname + "' has invalid rank " + std::to_string(n_dims);
            return false;
        }
        uint64_t dims[4] = {1ULL, 1ULL, 1ULL, 1ULL};
        uint64_t elems = 1ULL;
        for (uint32_t d = 0; d < n_dims; ++d) {
            if (!r.read_le(dims[d]) || dims[d] == 0ULL || mul_u64_overflow(elems, dims[d], elems)) {
                err = label + ": tensor '" + tname + "' has invalid or overflowing dimensions";
                return false;
            }
        }
        uint32_t raw_type = 0;
        uint64_t offset = 0;
        if (!r.read_le(raw_type) || !r.read_le(offset)) {
            err = label + ": truncated type or offset on tensor '" + tname + "'";
            return false;
        }

        bool is_a = false;
        std::string raw_base;
        if (tname.size() > 7u && tname.compare(tname.size() - 7u, 7u, ".lora_a") == 0) {
            is_a = true;
            raw_base = tname.substr(0u, tname.size() - 7u);
        } else if (tname.size() > 7u && tname.compare(tname.size() - 7u, 7u, ".lora_b") == 0) {
            is_a = false;
            raw_base = tname.substr(0u, tname.size() - 7u);
        } else {
            err = label + ": unexpected non-LoRA tensor '" + tname + "' (expected '*.lora_a' or '*.lora_b')";
            return false;
        }

        if (raw_base.rfind("token_embd", 0) == 0) {
            err = label + ": unsupported token embedding LoRA tensor '" + tname +
                  "' (Phase 1 supports linear projections only)";
            return false;
        }
        if (n_dims > 3u) {
            err = label + ": tensor '" + tname + "' has " + std::to_string(n_dims) +
                  " dimensions (expected 2D or 3D LoRA matrix)";
            return false;
        }

        LoraDType dtype = LoraDType::F32;
        if (!parse_lora_dtype(raw_type, dtype)) {
            err = label + ": tensor '" + tname + "' has unsupported GGUF tensor type " +
                  std::to_string(raw_type) + " (expected F32, F16, or BF16)";
            return false;
        }

        uint64_t byte_size = 0;
        if (mul_u64_overflow(elems, static_cast<uint64_t>(lora_dtype_bytes(dtype)), byte_size)) {
            err = label + ": byte size overflows on tensor '" + tname + "'";
            return false;
        }

        std::string canonical = raw_base;
        auto target_it = schema.targets.find(canonical);
        if (target_it == schema.targets.end() &&
            !(canonical.size() > 7u && canonical.compare(canonical.size() - 7u, 7u, ".weight") == 0)) {
            const std::string with_weight = canonical + ".weight";
            target_it = schema.targets.find(with_weight);
            if (target_it != schema.targets.end()) canonical = with_weight;
        }
        if (target_it == schema.targets.end()) {
            int32_t blk_layer = -1;
            if (parse_blk_layer_prefix(canonical, blk_layer) && blk_layer >= schema.n_layers) {
                if (blk_layer < schema.n_layers + schema.n_mtp_layers) {
                    err = label + ": tensor '" + tname + "' targets MTP drafter block " +
                          std::to_string(blk_layer) + " outside the " + std::to_string(schema.n_layers) +
                          " trunk layers";
                } else {
                    err = label + ": tensor '" + tname + "' targets layer " + std::to_string(blk_layer) +
                          ", model has " + std::to_string(schema.n_layers) + " layers";
                }
                return false;
            }
            err = label + ": unsupported or mismatched LoRA target '" + raw_base + "' for this model geometry";
            return false;
        }

        const bool expert = is_lora_expert(target_it->second.target);
        if (expert != (n_dims == 3u) || expert != is_moe_expert_tensor_name(canonical) ||
            (expert && (schema.n_experts <= 0 || dims[2] != static_cast<uint64_t>(schema.n_experts)))) {
            err = label + ": invalid dimensions or expert count for '" + tname + "'";
            return false;
        }
        PendingPair& slot = pending[canonical];
        if (slot.canonical_base.empty()) {
            slot.canonical_base = canonical;
            slot.target_shape = target_it->second;
        }
        RawHalf& half = is_a ? slot.a : slot.b;
        if (half.present) {
            err = label + ": duplicate LoRA " + std::string(is_a ? "A" : "B") +
                  " tensor for base target '" + canonical + "'";
            return false;
        }
        half.present = true;
        half.raw_name = std::move(tname);
        half.n_dims = n_dims;
        for (int d = 0; d < 4; ++d) half.dims[d] = dims[d];
        half.dtype = dtype;
        half.offset = offset;
        half.byte_size = byte_size;
    }

    for (const auto& entry : overrides) {
        if (pending.count(entry.first) == 0) {
            err = label + ": alpha override has no LoRA pair for " + entry.first;
            return false;
        }
    }
    const uint64_t header_end = r.tell();
    if (header_end > (std::numeric_limits<uint64_t>::max)() - (alignment - 1ULL)) {
        err = label + ": GGUF data offset overflows";
        return false;
    }
    const uint64_t data_offset = ((header_end + alignment - 1ULL) / alignment) * alignment;
    if (data_offset > r.size()) {
        err = label + ": file ends before GGUF tensor payload section";
        return false;
    }
    const uint64_t data_bytes = r.size() - data_offset;

    std::vector<const PendingPair*> ordered;
    ordered.reserve(pending.size());
    for (const auto& kv : pending) ordered.push_back(&kv.second);
    std::sort(ordered.begin(), ordered.end(), [](const PendingPair* lhs, const PendingPair* rhs) {
        if (lhs->target_shape.layer != rhs->target_shape.layer) {
            return lhs->target_shape.layer < rhs->target_shape.layer;
        }
        return static_cast<int>(lhs->target_shape.target) < static_cast<int>(rhs->target_shape.target);
    });

    uint64_t total_payload_bytes = 0;
    for (const PendingPair* pp : ordered) {
        if (!pp->a.present || !pp->b.present) {
            err = label + ": incomplete LoRA pair for '" + pp->canonical_base + "' (missing " +
                  std::string(!pp->a.present ? ".lora_a" : ".lora_b") + ")";
            return false;
        }
        const int64_t want_in = pp->target_shape.n_in;
        const int64_t want_out = pp->target_shape.n_out;
        const uint32_t ndim = is_lora_expert(pp->target_shape.target) ? 3u : 2u;
        if (pp->a.n_dims != ndim || pp->a.dims[0] != static_cast<uint64_t>(want_in)) {
            err = label + ": tensor '" + pp->a.raw_name + "' has shape [" + std::to_string(pp->a.dims[0]) +
                  ", " + std::to_string(pp->a.dims[1]) + "], expected [" + std::to_string(want_in) + ", r]";
            return false;
        }
        const uint64_t rank_u64 = pp->a.dims[1];
        if (rank_u64 == 0ULL || rank_u64 > static_cast<uint64_t>(kMaxLoraRank)) {
            err = label + ": tensor '" + pp->a.raw_name + "' has unsupported LoRA rank " +
                  std::to_string(rank_u64) + " (supported range is 1.." + std::to_string(kMaxLoraRank) + ")";
            return false;
        }
        const bool b_shape_ok =
            (pp->b.n_dims == ndim && pp->b.dims[0] == rank_u64 && pp->b.dims[1] == static_cast<uint64_t>(want_out)) ||
            (ndim == 2 && want_out == 1 && pp->b.n_dims == 1u && pp->b.dims[0] == rank_u64);
        if (!b_shape_ok) {
            err = label + ": tensor '" + pp->b.raw_name + "' has shape [" + std::to_string(pp->b.dims[0]) +
                  ", " + std::to_string(pp->b.dims[1]) + "], expected [" + std::to_string(rank_u64) +
                  ", " + std::to_string(want_out) + "]";
            return false;
        }
        for (const RawHalf* h : {&pp->a, &pp->b}) {
            if ((h->offset % alignment) != 0ULL) {
                err = label + ": tensor '" + h->raw_name + "' offset is not aligned to " + std::to_string(alignment);
                return false;
            }
            if (h->offset > data_bytes || h->byte_size > data_bytes - h->offset) {
                err = label + ": tensor '" + h->raw_name + "' payload exceeds file bounds";
                return false;
            }
            if (h->byte_size > kMaxLoraPayloadBytes - total_payload_bytes) {
                err = label + ": total LoRA payload exceeds safety limit";
                return false;
            }
            total_payload_bytes += h->byte_size;
        }

        const auto it = overrides.find(pp->canonical_base);
        const float alpha = it == overrides.end() ? out.alpha : it->second;
        const double eff_scale_f64 =
            (static_cast<double>(alpha) / static_cast<double>(rank_u64)) * static_cast<double>(user_scale);
        const float eff_scale_f32 = static_cast<float>(eff_scale_f64);
        if (!std::isfinite(eff_scale_f64) ||
            std::fabs(eff_scale_f64) > static_cast<double>((std::numeric_limits<float>::max)()) ||
            !std::isfinite(eff_scale_f32)) {
            err = label + ": effective LoRA scale (alpha / r) * scale overflows float32 on '" +
                  pp->canonical_base + "'";
            return false;
        }
        if (user_scale != 0.0f && eff_scale_f32 == 0.0f) {
            err = label + ": non-zero effective LoRA scale (alpha / r) * scale underflows float32 to zero on '" +
                  pp->canonical_base + "'";
            return false;
        }
    }

    struct TensorByteSpan {
        uint64_t begin = 0;
        uint64_t end = 0;
        const std::string* raw_name = nullptr;
    };
    std::vector<TensorByteSpan> spans;
    spans.reserve(ordered.size() * 2u);
    for (const PendingPair* pp : ordered) {
        spans.push_back(TensorByteSpan{pp->a.offset, pp->a.offset + pp->a.byte_size, &pp->a.raw_name});
        spans.push_back(TensorByteSpan{pp->b.offset, pp->b.offset + pp->b.byte_size, &pp->b.raw_name});
    }
    std::sort(spans.begin(), spans.end(), [](const TensorByteSpan& lhs, const TensorByteSpan& rhs) {
        if (lhs.begin != rhs.begin) return lhs.begin < rhs.begin;
        return lhs.end < rhs.end;
    });
    for (std::size_t i = 1; i < spans.size(); ++i) {
        if (spans[i].begin < spans[i - 1].end) {
            err = label + ": overlapping tensor payload ranges between '" + *spans[i - 1].raw_name +
                  "' and '" + *spans[i].raw_name + "'";
            return false;
        }
    }

    uint64_t digest = 14695981039346656037ULL;
    digest = fnv1a64(digest, &out.alpha, sizeof(out.alpha));
    digest = fnv1a64(digest, &out.user_scale, sizeof(out.user_scale));

    out.pairs.reserve(ordered.size());
    for (const PendingPair* pp : ordered) {
        LoraPairData pair;
        pair.base_name = pp->canonical_base;
        pair.layer = pp->target_shape.layer;
        pair.target = pp->target_shape.target;
        pair.n_in = static_cast<int32_t>(pp->target_shape.n_in);
        pair.n_out = static_cast<int32_t>(pp->target_shape.n_out);
        pair.rank = static_cast<int32_t>(pp->a.dims[1]);
        if (pp->a.n_dims == 3) pair.n_experts = schema.n_experts;
        const auto override_it = overrides.find(pair.base_name);
        if (override_it != overrides.end()) {
            pair.alpha_override = override_it->second;
            digest = fnv1a64(digest, &pair.alpha_override, sizeof(pair.alpha_override));
        }
        pair.a_type = pp->a.dtype;
        pair.b_type = pp->b.dtype;
        pair.a_bytes.resize(static_cast<std::size_t>(pp->a.byte_size));
        pair.b_bytes.resize(static_cast<std::size_t>(pp->b.byte_size));

        if (!r.seek(data_offset + pp->a.offset) || !r.read_bytes(pair.a_bytes.data(), pair.a_bytes.size())) {
            err = label + ": failed reading payload of tensor '" + pp->a.raw_name + "'";
            return false;
        }
        if (!verify_payload_finite(pair.a_bytes, pair.a_type, label, pp->a.raw_name, err)) {
            return false;
        }
        if (!r.seek(data_offset + pp->b.offset) || !r.read_bytes(pair.b_bytes.data(), pair.b_bytes.size())) {
            err = label + ": failed reading payload of tensor '" + pp->b.raw_name + "'";
            return false;
        }
        if (!verify_payload_finite(pair.b_bytes, pair.b_type, label, pp->b.raw_name, err)) {
            return false;
        }

        out.max_rank = (std::max)(out.max_rank, pair.rank);
        const uint8_t tgt_u8 = static_cast<uint8_t>(pair.target);
        const uint32_t a_dt = static_cast<uint32_t>(pair.a_type);
        const uint32_t b_dt = static_cast<uint32_t>(pair.b_type);
        digest = fnv1a64(digest, &pair.layer, sizeof(pair.layer));
        digest = fnv1a64(digest, &tgt_u8, sizeof(tgt_u8));
        digest = fnv1a64(digest, &pair.rank, sizeof(pair.rank));
        digest = fnv1a64(digest, &a_dt, sizeof(a_dt));
        digest = fnv1a64(digest, pair.a_bytes.data(), pair.a_bytes.size());
        digest = fnv1a64(digest, &b_dt, sizeof(b_dt));
        digest = fnv1a64(digest, pair.b_bytes.data(), pair.b_bytes.size());

        out.pairs.push_back(std::move(pair));
    }

    out.digest = digest;
    return true;
}

} // namespace lora_detail

inline bool load_lora_gguf_memory(const void* data,
                                  std::size_t size,
                                  const std::string& label,
                                  float user_scale,
                                  const LoraModelSchema& schema,
                                  LoraAdapterData& out,
                                  std::string& err) {
    if (data == nullptr && size != 0u) {
        err = label + ": null memory buffer";
        return false;
    }
    lora_detail::MemoryLoraByteReader reader(data, size);
    return lora_detail::load_lora_gguf_reader(reader, label, user_scale, schema, out, err);
}

inline bool load_lora_gguf_file(const std::string& path,
                                float user_scale,
                                const LoraModelSchema& schema,
                                LoraAdapterData& out,
                                std::string& err) {
    if (path.empty()) {
        err = "empty --lora file path";
        return false;
    }
    lora_detail::FileLoraByteReader reader(path);
    if (!reader.ok()) {
        err = "cannot open LoRA GGUF file: " + path;
        return false;
    }
    return lora_detail::load_lora_gguf_reader(reader, path, user_scale, schema, out, err);
}

} // namespace tundra::core
