// SPDX-License-Identifier: MIT
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace {

[[noreturn]] void fail(const char* group, const char* msg, int line) {
    std::cerr << "FAIL [" << group << ":" << line << "] " << msg << "\n";
    std::exit(1);
}

#define CHECK(group, cond)                                                               \
    do {                                                                                 \
        if (!(cond)) {                                                                   \
            fail(group, #cond, __LINE__);                                                \
        }                                                                                \
    } while (0)

// -----------------------------------------------------------------------------
// 1. apply-patch splicing and streaming parser
// -----------------------------------------------------------------------------
namespace apply_patch_model {

struct Replacement {
    std::size_t start_idx;
    std::size_t old_len;
    std::vector<int> new_lines;
    bool operator==(const Replacement& other) const {
        return start_idx == other.start_idx && old_len == other.old_len &&
               new_lines == other.new_lines;
    }
};

struct Chunk {
    std::optional<int> change_context;
    std::vector<int> old_lines;
    std::vector<int> new_lines;
    std::vector<std::pair<std::size_t, std::size_t>> ctx_indices;
    bool is_eof = false;
};

bool is_prefix_at(const std::vector<int>& lines, const std::vector<int>& pat, std::size_t idx) {
    if (idx + pat.size() > lines.size()) return false;
    for (std::size_t i = 0; i < pat.size(); ++i) {
        if (lines[idx + i] != pat[i]) return false;
    }
    return true;
}

std::optional<std::size_t> seek_sequence(const std::vector<int>& lines,
                                         const std::vector<int>& pat,
                                         std::size_t start,
                                         bool eof,
                                         bool fixed) {
    if (pat.empty()) {
        if (!fixed) return start;
        if (start > lines.size()) return std::nullopt;
        return eof ? lines.size() : start;
    }
    if (pat.size() > lines.size()) return std::nullopt;
    const std::size_t max_idx = lines.size() - pat.size();
    const std::size_t search_start = eof ? std::max(max_idx, start) : start;
    for (std::size_t i = search_start; i <= max_idx; ++i) {
        if (is_prefix_at(lines, pat, i)) return i;
    }
    return std::nullopt;
}

std::optional<std::vector<Replacement>> split_by_context(
    std::size_t start_idx,
    const std::vector<int>& pat,
    const std::vector<int>& new_slice,
    const std::vector<std::pair<std::size_t, std::size_t>>& ctxs) {
    std::vector<Replacement> out;
    std::size_t old_start = 0;
    std::size_t new_start = 0;
    for (const auto& [old_ctx, new_ctx] : ctxs) {
        if (old_ctx >= pat.size() || new_ctx >= new_slice.size()) break;
        if (old_ctx < old_start || new_ctx < new_start) return std::nullopt;
        if (old_start != old_ctx || new_start != new_ctx) {
            out.push_back({start_idx + old_start, old_ctx - old_start,
                           std::vector<int>(new_slice.begin() + static_cast<std::ptrdiff_t>(new_start),
                                            new_slice.begin() + static_cast<std::ptrdiff_t>(new_ctx))});
        }
        old_start = old_ctx + 1;
        new_start = new_ctx + 1;
    }
    if (old_start != pat.size() || new_start != new_slice.size()) {
        out.push_back({start_idx + old_start, pat.size() - old_start,
                       std::vector<int>(new_slice.begin() + static_cast<std::ptrdiff_t>(new_start),
                                        new_slice.end())});
    }
    return out;
}

std::optional<std::vector<Replacement>> compute_replacements(const std::vector<int>& orig,
                                                             const std::vector<Chunk>& chunks,
                                                             bool fixed) {
    std::vector<Replacement> acc;
    std::size_t line_index = 0;
    for (const auto& chunk : chunks) {
        if (chunk.change_context.has_value()) {
            auto idx = seek_sequence(orig, {*chunk.change_context}, line_index, false, fixed);
            if (!idx.has_value()) return std::nullopt;
            line_index = *idx + 1;
        }
        if (chunk.old_lines.empty()) {
            const std::size_t target =
                (fixed && chunk.change_context.has_value() && !chunk.is_eof) ? line_index : orig.size();
            acc.push_back({target, 0, chunk.new_lines});
            continue;
        }
        std::vector<int> pat = chunk.old_lines;
        std::vector<int> new_slice = chunk.new_lines;
        auto found = seek_sequence(orig, pat, line_index, chunk.is_eof, fixed);
        const bool can_strip = fixed ? (pat.size() > 1) : !pat.empty();
        if (!found.has_value() && can_strip && pat.back() == 0) {
            pat.pop_back();
            if (!new_slice.empty() && new_slice.back() == 0) new_slice.pop_back();
            found = seek_sequence(orig, pat, line_index, fixed ? true : chunk.is_eof, fixed);
        }
        if (!found.has_value()) return std::nullopt;
        auto reps = split_by_context(*found, pat, new_slice, chunk.ctx_indices);
        if (!reps.has_value()) return std::nullopt;
        acc.insert(acc.end(), reps->begin(), reps->end());
        line_index = *found + pat.size();
    }
    std::stable_sort(acc.begin(), acc.end(), [](const Replacement& a, const Replacement& b) {
        return a.start_idx < b.start_idx;
    });
    return acc;
}

enum class Mode { NotStarted, StartedPatch, AddFile, DeleteFile, UpdateFile, EndedPatch };
enum class LineKind { BeginPatch, EndPatch, Whitespace, Other };

std::optional<Mode> process_line(Mode m, LineKind k) {
    switch (m) {
        case Mode::NotStarted:
            return k == LineKind::BeginPatch ? std::optional<Mode>(Mode::StartedPatch) : std::nullopt;
        case Mode::StartedPatch:
        case Mode::AddFile:
        case Mode::DeleteFile:
        case Mode::UpdateFile:
            return k == LineKind::EndPatch ? Mode::EndedPatch : m;
        case Mode::EndedPatch:
            return k == LineKind::Whitespace ? std::optional<Mode>(Mode::EndedPatch) : std::nullopt;
    }
    return std::nullopt;
}

bool finish_mode(Mode m, std::optional<LineKind> trailing, bool fixed) {
    std::optional<Mode> after = m;
    if (trailing.has_value()) {
        if (*trailing == LineKind::EndPatch &&
            (!fixed || (m != Mode::NotStarted && m != Mode::EndedPatch))) {
            after = Mode::EndedPatch;
        } else {
            after = process_line(m, *trailing);
        }
    }
    return after == Mode::EndedPatch;
}

struct StreamLines {
    std::string buf;
    std::vector<std::string> done;
    void push(const std::string& s) {
        for (char c : s) {
            if (c == '\n') {
                if (!buf.empty() && buf.back() == '\r') buf.pop_back();
                done.push_back(buf);
                buf.clear();
            } else {
                buf.push_back(c);
            }
        }
    }
};

void run() {
    const char* g = "apply_patch";
    // Context-scoped pure addition
    auto up_ctx = compute_replacements({1, 2}, {{1, {}, {3}, {}, false}}, false);
    auto fx_ctx = compute_replacements({1, 2}, {{1, {}, {3}, {}, false}}, true);
    CHECK(g, up_ctx.has_value() && up_ctx->size() == 1 && (*up_ctx)[0] == (Replacement{2, 0, {3}}));
    CHECK(g, fx_ctx.has_value() && fx_ctx->size() == 1 && (*fx_ctx)[0] == (Replacement{1, 0, {3}}));

    // Single blank line EOF sentinel stripping
    auto up_blank = compute_replacements({1, 2}, {{std::nullopt, {0}, {3}, {}, true}}, false);
    auto fx_blank = compute_replacements({1, 2}, {{std::nullopt, {0}, {3}, {}, true}}, true);
    CHECK(g, up_blank.has_value() && up_blank->size() == 1 && (*up_blank)[0] == (Replacement{0, 0, {3}}));
    CHECK(g, !fx_blank.has_value());

    // Mid-file blank-line stripping when eof = false
    auto up_mid = compute_replacements({1, 2}, {{std::nullopt, {1, 0}, {3, 0}, {}, false}}, false);
    auto fx_mid = compute_replacements({1, 2}, {{std::nullopt, {1, 0}, {3, 0}, {}, false}}, true);
    CHECK(g, up_mid.has_value() && up_mid->size() == 1 && (*up_mid)[0] == (Replacement{0, 1, {3}}));
    CHECK(g, !fx_mid.has_value());
    auto fx_eof_ok = compute_replacements({2, 1}, {{std::nullopt, {1, 0}, {3, 0}, {}, false}}, true);
    CHECK(g, fx_eof_ok.has_value() && fx_eof_ok->size() == 1 && (*fx_eof_ok)[0] == (Replacement{1, 1, {3}}));

    // Unsorted context indices
    CHECK(g, !split_by_context(0, {1, 2}, {1, 2}, {{1, 1}, {0, 0}}).has_value());

    // StreamingPatchParser::finish bypasses and repair
    CHECK(g, finish_mode(Mode::NotStarted, LineKind::EndPatch, false));
    CHECK(g, finish_mode(Mode::EndedPatch, LineKind::EndPatch, false));
    CHECK(g, !finish_mode(Mode::NotStarted, LineKind::EndPatch, true));
    CHECK(g, !finish_mode(Mode::EndedPatch, LineKind::EndPatch, true));

    const Mode all_modes[] = {Mode::NotStarted, Mode::StartedPatch, Mode::AddFile,
                              Mode::DeleteFile, Mode::UpdateFile, Mode::EndedPatch};
    const std::optional<LineKind> all_lines[] = {std::nullopt, LineKind::BeginPatch, LineKind::EndPatch,
                                                 LineKind::Whitespace, LineKind::Other};
    for (Mode m : all_modes) {
        for (auto k : all_lines) {
            const auto with_nl = k.has_value() ? process_line(m, *k) : std::optional<Mode>(m);
            CHECK(g, finish_mode(m, k, true) == (with_nl == Mode::EndedPatch));
        }
    }

    // All binary splits of a CRLF multi-line patch stream
    const std::string sample = "a\r\nb\r\nc\n\r\nd";
    for (std::size_t i = 0; i <= sample.size(); ++i) {
        StreamLines whole, split;
        whole.push(sample);
        split.push(sample.substr(0, i));
        split.push(sample.substr(i));
        CHECK(g, whole.buf == split.buf && whole.done == split.done);
    }
}

}  // namespace apply_patch_model

// -----------------------------------------------------------------------------
// 2. Network NAT64 and global wildcards
// -----------------------------------------------------------------------------
namespace network_model {

struct IPv4 {
    std::uint8_t a, b, c, d;
};

enum class IpKind { V4, V4Mapped, Nat64, OtherV6 };

struct IpAddr {
    IpKind kind;
    IPv4 v4;
};

IpAddr canonical_for_restrictions(IpAddr ip) {
    if (ip.kind == IpKind::V4Mapped || ip.kind == IpKind::Nat64) return {IpKind::V4, ip.v4};
    return ip;
}

IpAddr to_canonical(IpAddr ip) {
    if (ip.kind == IpKind::V4Mapped) return {IpKind::V4, ip.v4};
    return ip;
}

enum class RuleKind { ExactV4, Prefix16V4, Prefix24V4, MappedPrefix16V4, Nat64All };

struct Rule {
    RuleKind kind;
    std::uint8_t a = 0, b = 0, c = 0, d = 0;
};

bool rule_matches_addr(const Rule& r, const IpAddr& addr) {
    switch (r.kind) {
        case RuleKind::ExactV4:
            return addr.kind == IpKind::V4 && addr.v4.a == r.a && addr.v4.b == r.b &&
                   addr.v4.c == r.c && addr.v4.d == r.d;
        case RuleKind::Prefix16V4:
            return addr.kind == IpKind::V4 && addr.v4.a == r.a && addr.v4.b == r.b;
        case RuleKind::Prefix24V4:
            return addr.kind == IpKind::V4 && addr.v4.a == r.a && addr.v4.b == r.b && addr.v4.c == r.c;
        case RuleKind::MappedPrefix16V4:
            return addr.kind == IpKind::V4Mapped && addr.v4.a == r.a && addr.v4.b == r.b;
        case RuleKind::Nat64All:
            return addr.kind == IpKind::Nat64;
    }
    return false;
}

bool matches_with_mapped(const Rule& r, const IpAddr& addr) {
    if (addr.kind == IpKind::V4) {
        return rule_matches_addr(r, addr) || rule_matches_addr(r, {IpKind::V4Mapped, addr.v4});
    }
    return rule_matches_addr(r, addr);
}

bool restricts_ip(const Rule& r, const IpAddr& ip, bool fixed) {
    const IpAddr dest = canonical_for_restrictions(ip);
    if (r.kind == RuleKind::ExactV4 && dest.kind == IpKind::V4 &&
        dest.v4.a == r.a && dest.v4.b == r.b && dest.v4.c == r.c && dest.v4.d == r.d) {
        return true;
    }
    if (!fixed) return matches_with_mapped(r, to_canonical(ip));
    const IpAddr tc = to_canonical(ip);
    const bool diff = tc.kind != dest.kind || tc.v4.a != dest.v4.a || tc.v4.b != dest.v4.b ||
                      tc.v4.c != dest.v4.c || tc.v4.d != dest.v4.d;
    return matches_with_mapped(r, dest) || (diff && matches_with_mapped(r, tc));
}

bool glob_match(const std::string& pat, const std::string& host) {
    std::size_t p = 0, h = 0;
    std::optional<std::pair<std::size_t, std::size_t>> star;
    while (h < host.size()) {
        if (p < pat.size() && pat[p] == '*') {
            star = {p + 1, h};
            ++p;
        } else if (p < pat.size() && (pat[p] == '?' || std::tolower(static_cast<unsigned char>(pat[p])) ==
                                                           std::tolower(static_cast<unsigned char>(host[h])))) {
            ++p;
            ++h;
        } else if (star.has_value()) {
            star->second += 1;
            p = star->first;
            h = star->second;
        } else {
            return false;
        }
    }
    while (p < pat.size() && pat[p] == '*') ++p;
    return p == pat.size();
}

bool is_global_wildcard_fixed(const std::string& pat) {
    bool has_star = false;
    int qmarks = 0;
    for (char ch : pat) {
        if (ch == '*') has_star = true;
        else if (ch == '?') ++qmarks;
        else return false;
    }
    return has_star && qmarks <= 1;
}

void run() {
    const char* g = "network";
    const Rule r16{RuleKind::Prefix16V4, 169, 254, 0, 0};
    const Rule r24{RuleKind::Prefix24V4, 8, 8, 8, 0};
    const Rule rroute{RuleKind::Nat64All};
    const IPv4 meta{169, 254, 169, 254};
    const IPv4 dns{8, 8, 8, 8};

    CHECK(g, restricts_ip(r16, {IpKind::V4, meta}, false));
    CHECK(g, restricts_ip(r16, {IpKind::V4Mapped, meta}, false));
    CHECK(g, !restricts_ip(r16, {IpKind::Nat64, meta}, false));
    CHECK(g, restricts_ip(r24, {IpKind::V4, dns}, false));
    CHECK(g, !restricts_ip(r24, {IpKind::Nat64, dns}, false));

    CHECK(g, restricts_ip(r16, {IpKind::Nat64, meta}, true));
    CHECK(g, restricts_ip(r24, {IpKind::Nat64, dns}, true));
    CHECK(g, restricts_ip(rroute, {IpKind::Nat64, meta}, true));
    CHECK(g, !restricts_ip(rroute, {IpKind::V4, meta}, true));

    // Exhaustive wildcard sweep over all non-empty strings of length 1..4 on {'a', '.'}
    const char* universal[] = {"?*", "*?", "*?*"};
    for (const char* pat : universal) {
        CHECK(g, std::string(pat) != "*");
        CHECK(g, is_global_wildcard_fixed(pat));
        for (int len = 1; len <= 4; ++len) {
            const int total = 1 << len;
            for (int mask = 0; mask < total; ++mask) {
                std::string host;
                for (int i = 0; i < len; ++i) host.push_back((mask & (1 << i)) ? 'a' : '.');
                CHECK(g, glob_match(pat, host));
            }
        }
    }
    CHECK(g, !is_global_wildcard_fixed("*.a"));
    CHECK(g, !is_global_wildcard_fixed("??*"));
}

}  // namespace network_model

// -----------------------------------------------------------------------------
// 3. Sandbox glob-prefix intersection and network merge lattice
// -----------------------------------------------------------------------------
namespace sandbox_model {

enum class NetState { Absent, Disabled, Enabled };

struct Profile {
    NetState net = NetState::Absent;
    bool has_fs = false;
    bool is_empty() const { return net == NetState::Absent && !has_fs; }
    bool operator==(const Profile& o) const { return net == o.net && has_fs == o.has_fs; }
};

NetState merge_net(NetState a, NetState b, bool fixed) {
    if (a == NetState::Enabled || b == NetState::Enabled) return NetState::Enabled;
    if (fixed && (a == NetState::Disabled || b == NetState::Disabled)) return NetState::Disabled;
    return NetState::Absent;
}

std::optional<Profile> merge_profile(std::optional<Profile> base,
                                     std::optional<Profile> perms,
                                     bool fixed) {
    if (!perms.has_value()) return base;
    if (!base.has_value()) return perms->is_empty() ? std::nullopt : perms;
    Profile merged{merge_net(base->net, perms->net, fixed), base->has_fs || perms->has_fs};
    return merged.is_empty() ? std::nullopt : std::optional<Profile>(merged);
}

std::string static_prefix(const std::string& pat, bool fixed) {
    std::string stop = fixed ? "*?[]{}\\" : "*?[]";
    const auto pos = pat.find_first_of(stop);
    if (pos == std::string::npos) return pat;
    std::string prefix = pat.substr(0, pos);
    if (!prefix.empty() && prefix.back() == '/') return prefix;
    const auto slash = prefix.rfind('/');
    return slash == std::string::npos ? "" : prefix.substr(0, slash + 1);
}

bool paths_overlap(const std::string& a, const std::string& b) {
    return a.rfind(b, 0) == 0 || b.rfind(a, 0) == 0;
}

void run() {
    const char* g = "sandbox";
    const std::string brace = "/workspace/{secrets,keys}/.env";
    const std::string esc = "/workspace/sec\\rets/.env";
    const std::string grant = "/workspace/secrets/";
    CHECK(g, !paths_overlap(static_prefix(brace, false), grant));
    CHECK(g, !paths_overlap(static_prefix(esc, false), grant));
    CHECK(g, paths_overlap(static_prefix(brace, true), grant));
    CHECK(g, paths_overlap(static_prefix(esc, true), grant));

    // Upstream erases explicit disabled state
    const Profile net_false{NetState::Disabled, false};
    const Profile fs_only{NetState::Absent, true};
    CHECK(g, !merge_profile(net_false, net_false, false).has_value());
    CHECK(g, merge_profile(net_false, fs_only, false) == std::optional<Profile>(fs_only));

    // Exhaustive semilattice laws for repaired mergeProfile
    const std::vector<std::optional<Profile>> all_norm = {
        std::nullopt,
        Profile{NetState::Absent, true},
        Profile{NetState::Disabled, false},
        Profile{NetState::Disabled, true},
        Profile{NetState::Enabled, false},
        Profile{NetState::Enabled, true},
    };
    for (const auto& a : all_norm) {
        CHECK(g, merge_profile(a, a, true) == a);
        CHECK(g, merge_profile(std::nullopt, a, true) == a);
        CHECK(g, merge_profile(a, std::nullopt, true) == a);
        for (const auto& b : all_norm) {
            CHECK(g, merge_profile(a, b, true) == merge_profile(b, a, true));
            for (const auto& c : all_norm) {
                CHECK(g, merge_profile(merge_profile(a, b, true), c, true) ==
                             merge_profile(a, merge_profile(b, c, true), true));
            }
        }
    }
}

}  // namespace sandbox_model

// -----------------------------------------------------------------------------
// 4. ExecPolicy fingerprint, network preservation, Windows suffixes, host norm
// -----------------------------------------------------------------------------
namespace execpolicy_model {

enum class Decision { Allow = 0, Prompt = 1, PromptUser = 2, Forbidden = 3 };
enum class Protocol { Http, Https, Socks5Tcp, Socks5Udp };

struct NetworkRule {
    int host;
    Protocol proto;
    Decision decision;
};

Decision effective_decision(const std::vector<NetworkRule>& rules, int host, Protocol proto) {
    Decision d = Decision::Allow;
    for (const auto& r : rules) {
        if (r.host == host && r.proto == proto) d = r.decision;
    }
    return d;
}

std::vector<int> compiled_denied(const std::vector<NetworkRule>& rules) {
    std::vector<int> denied;
    for (const auto& r : rules) {
        if (r.decision == Decision::Allow) {
            denied.erase(std::remove(denied.begin(), denied.end(), r.host), denied.end());
        } else if (r.decision == Decision::Forbidden) {
            denied.erase(std::remove(denied.begin(), denied.end(), r.host), denied.end());
            denied.push_back(r.host);
        }
    }
    return denied;
}

bool preserves_upstream(const std::vector<NetworkRule>& snap,
                        const std::vector<NetworkRule>& managed) {
    auto req = compiled_denied(managed);
    auto got = compiled_denied(snap);
    for (int h : req) {
        if (std::find(got.begin(), got.end(), h) == got.end()) return false;
    }
    return true;
}

bool preserves_fixed(const std::vector<NetworkRule>& snap,
                     const std::vector<NetworkRule>& managed) {
    for (const auto& r : managed) {
        if (static_cast<int>(effective_decision(snap, r.host, r.proto)) <
            static_cast<int>(effective_decision(managed, r.host, r.proto))) {
            return false;
        }
    }
    return true;
}

std::string strip_trailing_dots(std::string s) {
    while (!s.empty() && s.back() == '.') s.pop_back();
    return s;
}

std::string strip_port_once(const std::string& s) {
    const auto pos = s.rfind(':');
    if (pos == std::string::npos || pos == 0 || pos + 1 >= s.size()) return s;
    if (s.find(':') != pos) return s;
    for (std::size_t i = pos + 1; i < s.size(); ++i) {
        if (!std::isdigit(static_cast<unsigned char>(s[i]))) return s;
    }
    return s.substr(0, pos);
}

std::optional<std::string> normalize_host(std::string s, bool fixed) {
    if (s.empty()) return std::nullopt;
    if (fixed && s.find('@') != std::string::npos) return std::nullopt;
    if (fixed) s = strip_trailing_dots(s);
    s = strip_port_once(s);
    s = strip_trailing_dots(s);
    return s.empty() ? std::nullopt : std::optional<std::string>(s);
}

std::string win_lookup_key(std::string s) {
    for (const char* suffix : {".exe", ".cmd", ".bat", ".com"}) {
        const std::size_t n = std::char_traits<char>::length(suffix);
        if (s.size() > n && s.compare(s.size() - n, n, suffix) == 0) {
            return s.substr(0, s.size() - n);
        }
    }
    return s;
}

void run() {
    const char* g = "execpolicy";
    // 1. Protocol conflation
    const std::vector<NetworkRule> m1 = {{0, Protocol::Https, Decision::Forbidden}};
    const std::vector<NetworkRule> s1 = {{0, Protocol::Https, Decision::Allow},
                                         {0, Protocol::Http, Decision::Forbidden}};
    CHECK(g, preserves_upstream(s1, m1));
    CHECK(g, !preserves_fixed(s1, m1));

    // 2. Masked denial
    const std::vector<NetworkRule> m2 = {{0, Protocol::Https, Decision::Forbidden},
                                         {0, Protocol::Http, Decision::Allow}};
    CHECK(g, preserves_upstream({}, m2));
    CHECK(g, !preserves_fixed({}, m2));

    // 3. Dropped prompt rule
    const std::vector<NetworkRule> m3 = {{0, Protocol::Https, Decision::Prompt}};
    CHECK(g, preserves_upstream({}, m3));
    CHECK(g, !preserves_fixed({}, m3));

    // Windows .exe/.cmd lookup normalization
    CHECK(g, win_lookup_key("git") != "git.exe");
    CHECK(g, win_lookup_key("git") == win_lookup_key("git.exe"));
    CHECK(g, win_lookup_key("git") == win_lookup_key("git.cmd"));

    // Host normalization
    CHECK(g, normalize_host("api.example.com:443.", false) == std::optional<std::string>("api.example.com:443"));
    CHECK(g, normalize_host("user@api.example.com", false) == std::optional<std::string>("user@api.example.com"));
    CHECK(g, normalize_host("api.example.com:443.", true) == std::optional<std::string>("api.example.com"));
    CHECK(g, !normalize_host("user@api.example.com", true).has_value());
}

}  // namespace execpolicy_model

// -----------------------------------------------------------------------------
// 5. Shell safety wrappers and parse_command
// -----------------------------------------------------------------------------
namespace shell_model {

bool has_force(const std::vector<std::string>& args) {
    for (const auto& a : args) {
        if (a == "--") return false;
        if (a == "--force") return true;
        if (a.size() >= 2 && a[0] == '-' && a[1] != '-' && a.find('f') != std::string::npos) return true;
    }
    return false;
}

bool is_forced_rm(const std::vector<std::string>& cmd, std::size_t idx, bool fixed) {
    if (idx >= cmd.size()) return false;
    const std::string& head = cmd[idx];
    if (head == "rm") {
        std::vector<std::string> rest(cmd.begin() + static_cast<std::ptrdiff_t>(idx + 1), cmd.end());
        return has_force(rest);
    }
    if (head == "sudo") {
        std::size_t j = idx + 1;
        if (fixed) {
            while (j < cmd.size()) {
                if (cmd[j] == "--") {
                    ++j;
                    break;
                }
                if (cmd[j] == "-u" && j + 1 < cmd.size()) {
                    j += 2;
                    continue;
                }
                break;
            }
        }
        return is_forced_rm(cmd, j, fixed);
    }
    if (head == "env") {
        std::size_t j = idx + 1;
        while (j < cmd.size()) {
            if (cmd[j] == "--") {
                ++j;
                break;
            }
            if (cmd[j] == "-i" || (cmd[j].find('=') != std::string::npos && cmd[j][0] != '-')) {
                ++j;
                continue;
            }
            if (fixed && (cmd[j] == "-u" || cmd[j] == "-S") && j + 1 < cmd.size()) {
                j += 2;
                continue;
            }
            break;
        }
        return is_forced_rm(cmd, j, fixed);
    }
    if (fixed && (head == "command" || head == "exec")) {
        std::size_t j = idx + 1;
        if (j < cmd.size() && cmd[j] == "--") ++j;
        return is_forced_rm(cmd, j, fixed);
    }
    return false;
}

std::optional<std::vector<std::string>> xargs_subcommand(const std::vector<std::string>& toks, bool include_d) {
    std::size_t i = 0;
    while (i < toks.size()) {
        const std::string& t = toks[i];
        if (t == "--") {
            if (i + 1 >= toks.size()) return std::nullopt;
            return std::vector<std::string>(toks.begin() + static_cast<std::ptrdiff_t>(i + 1), toks.end());
        }
        if (t.empty() || t[0] != '-') {
            return std::vector<std::string>(toks.begin() + static_cast<std::ptrdiff_t>(i), toks.end());
        }
        const bool takes_val = t == "-E" || t == "-e" || t == "-I" || t == "-L" ||
                               t == "-n" || t == "-P" || t == "-s" || (include_d && t == "-d");
        i += takes_val ? 2 : 1;
    }
    return std::nullopt;
}

void run() {
    const char* g = "shell_safety";
    CHECK(g, is_forced_rm({"sudo", "rm", "-rf", "/tmp/example"}, 0, false));
    const std::vector<std::vector<std::string>> bypasses = {
        {"sudo", "-u", "root", "rm", "-rf", "/tmp/example"},
        {"sudo", "--", "rm", "-rf", "/tmp/example"},
        {"env", "-u", "FOO", "rm", "-rf", "/tmp/example"},
        {"env", "-S", "split", "rm", "-rf", "/tmp/example"},
        {"command", "rm", "-rf", "/tmp/example"},
        {"exec", "rm", "-rf", "/tmp/example"},
    };
    for (const auto& cmd : bypasses) {
        CHECK(g, !is_forced_rm(cmd, 0, false));
        CHECK(g, is_forced_rm(cmd, 0, true));
    }

    auto x_up = xargs_subcommand({"-d", "\n", "perl", "-pi"}, false);
    auto x_fx = xargs_subcommand({"-d", "\n", "perl", "-pi"}, true);
    CHECK(g, x_up.has_value() && (*x_up)[0] == "\n");
    CHECK(g, x_fx.has_value() && (*x_fx)[0] == "perl");
}

}  // namespace shell_model

// -----------------------------------------------------------------------------
// 6. InlineHiddenTagParser, Truncation, and HeadTailBuffer
// -----------------------------------------------------------------------------
namespace streaming_model {

struct Spec {
    int id;
    std::string open_tag;
    std::string close_tag;
};

struct Out {
    std::string vis;
    std::vector<std::pair<int, std::string>> ext;
    bool operator==(const Out& o) const { return vis == o.vis && ext == o.ext; }
    bool operator!=(const Out& o) const { return !(*this == o); }
};

std::size_t longest_suffix_prefix(const std::string& s, const std::string& needle) {
    const std::size_t limit = std::min(s.size(), needle.size() > 0 ? needle.size() - 1 : 0);
    for (std::size_t len = limit; len > 0; --len) {
        if (s.compare(s.size() - len, len, needle, 0, len) == 0) return len;
    }
    return 0;
}

std::optional<std::pair<std::size_t, std::size_t>> find_next_open(const std::vector<Spec>& specs,
                                                                  const std::string& pending) {
    bool has = false;
    std::size_t best_pos = 0, best_len = 0, best_idx = 0;
    for (std::size_t i = 0; i < specs.size(); ++i) {
        const auto pos = pending.find(specs[i].open_tag);
        if (pos == std::string::npos) continue;
        const std::size_t len = specs[i].open_tag.size();
        if (!has || pos < best_pos || (pos == best_pos && (len > best_len || (len == best_len && i < best_idx)))) {
            has = true;
            best_pos = pos;
            best_len = len;
            best_idx = i;
        }
    }
    if (!has) return std::nullopt;
    return std::pair<std::size_t, std::size_t>{best_pos, best_idx};
}

bool has_earlier_or_longer(const std::vector<Spec>& specs,
                           const std::string& pending,
                           std::size_t open_idx,
                           std::size_t open_len) {
    if (specs.size() <= 1) return false;
    for (const auto& sp : specs) {
        const std::size_t limit = std::min(pending.size(), sp.open_tag.size() > 0 ? sp.open_tag.size() - 1 : 0);
        for (std::size_t len = 1; len <= limit; ++len) {
            if (pending.compare(pending.size() - len, len, sp.open_tag, 0, len) == 0) {
                const std::size_t start = pending.size() - len;
                if (start < open_idx || (start == open_idx && sp.open_tag.size() > open_len)) {
                    return true;
                }
            }
        }
    }
    return false;
}

Out run_inline(const std::vector<Spec>& specs, const std::vector<std::string>& chunks, bool fixed) {
    std::string pending;
    bool active = false;
    int active_id = -1;
    std::string active_close;
    std::string active_body;
    Out out;

    auto drain = [&](bool eof) {
        while (true) {
            if (active) {
                const auto pos = pending.find(active_close);
                if (pos != std::string::npos) {
                    active_body.append(pending, 0, pos);
                    out.ext.push_back({active_id, active_body});
                    pending.erase(0, pos + active_close.size());
                    active = false;
                    active_body.clear();
                    continue;
                }
                if (eof) {
                    active_body.append(pending);
                    pending.clear();
                    out.ext.push_back({active_id, active_body});
                    active = false;
                    active_body.clear();
                    return;
                }
                const std::size_t keep = longest_suffix_prefix(pending, active_close);
                const std::size_t take = pending.size() - keep;
                active_body.append(pending, 0, take);
                pending.erase(0, take);
                return;
            }
            const auto found = find_next_open(specs, pending);
            if (found.has_value()) {
                const auto [open_idx, spec_idx] = *found;
                const Spec& sp = specs[spec_idx];
                if (fixed && !eof && has_earlier_or_longer(specs, pending, open_idx, sp.open_tag.size())) {
                    std::size_t keep = 0;
                    for (const auto& s : specs) keep = std::max(keep, longest_suffix_prefix(pending, s.open_tag));
                    const std::size_t take = pending.size() - keep;
                    out.vis.append(pending, 0, take);
                    pending.erase(0, take);
                    return;
                }
                out.vis.append(pending, 0, open_idx);
                pending.erase(0, open_idx + sp.open_tag.size());
                active = true;
                active_id = sp.id;
                active_close = sp.close_tag;
                active_body.clear();
                continue;
            }
            if (eof) {
                out.vis.append(pending);
                pending.clear();
                return;
            }
            std::size_t keep = 0;
            for (const auto& s : specs) keep = std::max(keep, longest_suffix_prefix(pending, s.open_tag));
            const std::size_t take = pending.size() - keep;
            out.vis.append(pending, 0, take);
            pending.erase(0, take);
            return;
        }
    };

    for (const auto& c : chunks) {
        pending.append(c);
        drain(false);
    }
    if (fixed) {
        drain(true);
    } else if (active) {
        active_body.append(pending);
        out.ext.push_back({active_id, active_body});
    } else {
        out.vis.append(pending);
    }
    return out;
}

struct Buf {
    std::vector<int> head;
    std::vector<int> tail;
    std::size_t omitted = 0;
    bool operator==(const Buf& o) const {
        return head == o.head && tail == o.tail && omitted == o.omitted;
    }
};

std::size_t head_budget(std::size_t m) { return m / 2; }
std::size_t tail_budget(std::size_t m) { return m - head_budget(m); }

std::vector<int> fill_head(std::size_t m, Buf& b, const std::vector<int>& chunk) {
    const std::size_t rem = head_budget(m) - b.head.size();
    const std::size_t take = std::min(rem, chunk.size());
    b.head.insert(b.head.end(), chunk.begin(), chunk.begin() + static_cast<std::ptrdiff_t>(take));
    return std::vector<int>(chunk.begin() + static_cast<std::ptrdiff_t>(take), chunk.end());
}

void push_tail(std::size_t m, Buf& b, const std::vector<int>& chunk) {
    const std::size_t rem = tail_budget(m) - b.tail.size();
    const std::size_t excess = chunk.size() > rem ? chunk.size() - rem : 0;
    b.omitted += excess;
    if (excess <= b.tail.size()) {
        b.tail.erase(b.tail.begin(), b.tail.begin() + static_cast<std::ptrdiff_t>(excess));
        b.tail.insert(b.tail.end(), chunk.begin(), chunk.end());
    } else {
        const std::size_t skip = excess - b.tail.size();
        b.tail.assign(chunk.begin() + static_cast<std::ptrdiff_t>(skip), chunk.end());
    }
}

Buf from_bytes(std::size_t m, const std::vector<int>& xs) {
    Buf b;
    auto rest = fill_head(m, b, xs);
    push_tail(m, b, rest);
    return b;
}

Buf push_buffer(std::size_t m, Buf self, const Buf& other) {
    self.omitted += other.omitted;
    std::vector<int> overflow;
    if (self.head.empty()) {
        self.head = other.head;
    } else {
        overflow = fill_head(m, self, other.head);
    }
    if (other.tail.size() == tail_budget(m)) {
        self.omitted += self.tail.size() + overflow.size();
        self.tail = other.tail;
    } else {
        push_tail(m, self, overflow);
        if (self.tail.empty()) {
            self.tail = other.tail;
        } else {
            push_tail(m, self, other.tail);
        }
    }
    return self;
}

std::size_t rendered_offset(std::size_t rem_start,
                            std::size_t rem_end,
                            std::size_t marker_len,
                            std::size_t header_bytes,
                            std::size_t boundary) {
    if (boundary == 0) return 0;
    if (boundary <= rem_start) return header_bytes + boundary;
    const std::size_t tail = boundary > rem_end ? boundary - rem_end : 0;
    return header_bytes + rem_start + marker_len + tail;
}

void run() {
    const char* g = "streaming";
    const std::vector<Spec> same_off = {{0, "<a", ">"}, {1, "<a>", "</a>"}};
    const std::vector<Spec> early_off = {{0, "b", "z"}, {1, "abc", "w"}};

    // Bug witnesses
    CHECK(g, run_inline(same_off, {"<a", ">"}, false) != run_inline(same_off, {"<a>"}, false));
    CHECK(g, run_inline(early_off, {"ab", "cw"}, false) != run_inline(early_off, {"abcw"}, false));

    // All binary and ternary splits of repaired InlineHiddenTagParser
    const std::vector<std::pair<std::vector<Spec>, std::string>> cases = {
        {same_off, "<a>body</a>"},
        {early_off, "abcw"},
        {early_off, "ab"},
    };
    for (const auto& [specs, input] : cases) {
        const Out ref = run_inline(specs, {input}, true);
        for (std::size_t i = 0; i <= input.size(); ++i) {
            CHECK(g, run_inline(specs, {input.substr(0, i), input.substr(i)}, true) == ref);
            for (std::size_t j = i; j <= input.size(); ++j) {
                CHECK(g, run_inline(specs,
                                    {input.substr(0, i), input.substr(i, j - i), input.substr(j)},
                                    true) == ref);
            }
        }
    }

    // Truncation offset monotonicity and bounds sweep
    for (std::size_t orig = 0; orig <= 12; ++orig) {
        for (std::size_t rs = 0; rs <= orig; ++rs) {
            for (std::size_t re = rs; re <= orig; ++re) {
                const std::size_t total = 2 + rs + 3 + (orig - re);
                std::size_t prev = 0;
                for (std::size_t b = 0; b <= orig; ++b) {
                    const std::size_t cur = rendered_offset(rs, re, 3, 2, b);
                    CHECK(g, cur >= prev);
                    CHECK(g, cur <= total);
                    prev = cur;
                }
            }
        }
    }

    // Exhaustive HeadTailBuffer monoid homomorphism for MAX_BYTES = 0..6
    for (std::size_t m = 0; m <= 6; ++m) {
        for (std::size_t lx = 0; lx <= m + 3; ++lx) {
            std::vector<int> xs(lx);
            for (std::size_t i = 0; i < lx; ++i) xs[i] = static_cast<int>(i + 1);
            const Buf bx = from_bytes(m, xs);
            CHECK(g, bx.head.size() + bx.tail.size() <= m);
            CHECK(g, bx.head.size() + bx.tail.size() + bx.omitted == lx);
            for (std::size_t ly = 0; ly <= m + 3; ++ly) {
                std::vector<int> ys(ly);
                for (std::size_t i = 0; i < ly; ++i) ys[i] = static_cast<int>(100 + i);
                std::vector<int> xy = xs;
                xy.insert(xy.end(), ys.begin(), ys.end());
                const Buf lhs = push_buffer(m, bx, from_bytes(m, ys));
                const Buf rhs = from_bytes(m, xy);
                CHECK(g, lhs == rhs);
            }
        }
    }
}

}  // namespace streaming_model

}  // namespace

int main() {
    apply_patch_model::run();
    network_model::run();
    sandbox_model::run();
    execpolicy_model::run();
    shell_model::run();
    streaming_model::run();
    std::cout << "All 6 CodexAudit C++17 companion test groups passed.\n";
    return 0;
}
