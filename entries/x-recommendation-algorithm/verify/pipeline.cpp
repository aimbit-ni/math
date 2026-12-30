// SPDX-License-Identifier: MIT
#include "hooks.hpp"
#include <algorithm>
#include <cmath>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>

namespace {
using Rows = std::vector<std::pair<int,int>>;
Rows attach(Rows input, const Rows& output) {
    if (input.size()==output.size())
        for (std::size_t i=0; i<input.size(); ++i) input[i].second = output[i].second;
    return input;
}

std::vector<int> place(const std::vector<int>& gaps, int first, int spacing) {
    std::vector<int> result;
    for (int ideal : {first,first+spacing}) {
        const int lower = result.empty() ? 1 :
            std::max(first+(spacing+1)/2,result.back()+2);
        auto start = std::lower_bound(gaps.begin(),gaps.end(),lower);
        if (start==gaps.end()) break;
        result.push_back(*std::min_element(start,gaps.end(),[ideal](int x,int y) {
            return std::abs(x-ideal)<std::abs(y-ideal);
        }));
    }
    return result;
}

struct Post { int id, author; bool reply; };
struct Store {
    std::map<int,Post> payload;
    std::map<std::pair<int,bool>,std::vector<int>> index;
    std::set<int> rejected;
    std::deque<std::pair<int,int>> deletions;

    void insert(Post post) {
        if (rejected.count(post.id)) return;
        if (payload.insert_or_assign(post.id,post).second)
            index[{post.author,post.reply}].push_back(post.id);
    }
    void erase(int id, int time) {
        payload.erase(id);
        rejected.insert(id);
        deletions.emplace_back(id,time);
    }
    void trim(int now, int retention) {
        while (!deletions.empty() && now-deletions.front().second>retention) {
            const int id = deletions.front().first;
            rejected.erase(id);
            payload.erase(id);
            deletions.pop_front();
        }
    }
};

void thunder() {
    Store s;
    s.insert({1,7,false});
    s.insert({1,9,true});
    const auto post = s.payload.at(s.index.at({7,false}).at(0));
    check(post.author==9 && post.reply && !s.index.count({9,true}),"stale original index");

    Store replay;
    replay.erase(1,100);
    replay.erase(1,300);
    replay.insert({1,7,false});
    check(replay.payload.empty(),"rejected before trim");
    replay.trim(300,100);
    check(replay.deletions.size()==1 && replay.deletions.front()==std::make_pair(1,300) &&
          !replay.rejected.count(1),"fresh marker without rejection");
    replay.insert({1,7,false});
    check(replay.payload.count(1)==1,"replay after trim");

    Store reversed;
    reversed.erase(1,300);
    reversed.erase(2,100);
    reversed.trim(300,100);
    check(reversed.rejected.count(2)==1,"out-of-order marker blocked");

    Store scan;
    for (int id=1; id<=501; ++id) scan.insert({id,7,false});
    for (int id=2; id<=501; ++id) scan.erase(id,300);
    const auto& keys = scan.index.at({7,false});
    const auto live = [&](int id) { return scan.payload.count(id)>0; };
    check(keys.size()==501 && std::none_of(keys.rbegin(),keys.rbegin()+500,live) &&
          live(keys.front()),"scan limit before lookup");
}
} // namespace

void test_pipeline() {
    const Rows input{{1,0},{2,0}};
    check(attach(input,{{2,90}})==input,"mismatch discarded");
    check(attach(input,{{2,90},{1,10}})==Rows{{1,90},{2,10}},"positional misalignment");
    const auto scale = [](double score, int prior) {
        return score*(0.25+0.75*std::pow(0.5,prior));
    };
    near(scale(-5,1),-3.125,"second occurrence");
    check(scale(-5,1)>scale(-4,0) && scale(5,1)<scale(4,0),"signed ranking");
    check(place({6,8},1,9-1)==std::vector<int>{6,8},"delayed safe gap");
    check(place({1,3,9},1,8)==std::vector<int>{1,9},"unobstructed gaps");
    thunder();
    std::cout << "Positional updates, signed diversity, ad gaps and Thunder state OK\n";
}
