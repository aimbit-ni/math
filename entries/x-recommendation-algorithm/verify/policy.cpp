// SPDX-License-Identifier: MIT
#include "hooks.hpp"
#include <cstdint>
#include <iostream>
#include <limits>

namespace {
enum class Notice { soft, interstitial, drop };
int severity(Notice n) { return n==Notice::drop ? 17 : 13; }
Notice first(Notice a, Notice b) { return severity(b)>severity(a) ? b : a; }

// Model signed wrapping subtraction without signed overflow or an
// implementation-defined conversion of an out-of-range unsigned integer.
bool live(std::int64_t expiry, std::int64_t now) {
    const auto delta = std::uint64_t(expiry)-std::uint64_t(now);
    return delta>0 && delta<(std::uint64_t{1}<<63);
}

int budget(int caller, int statement) {
    return caller<statement ? caller : statement+100;
}
} // namespace

void test_policy() {
    const auto a=Notice::soft, b=Notice::interstitial, d=Notice::drop;
    check(first(a,b)==a && first(b,a)==b && first(a,d)==d,"stable severity ties");
    for (auto x : {a,b,d}) for (auto y : {a,b,d}) for (auto z : {a,b,d})
        check(first(first(x,y),z)==first(x,first(y,z)),"associative priority");
    using Time = std::numeric_limits<std::int64_t>;
    check(live(Time::min(),10000) && !live(Time::max(),-1),"wrapped expiry");
    check(!live(10000,10000) && live(10001,10000) && !live(9999,10000),"ordinary expiry");
    check(budget(149,150)==149 && budget(150,150)==250 && budget(151,150)==250,"slack jump");
    for (int t=0; t<=300; ++t)
        check((budget(t,150)>t)==(150<=t && t<250),"slack interval");
    std::cout << "Stable notices, wrapped expiry and deadline slack OK\n";
}
