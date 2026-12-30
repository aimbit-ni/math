// SPDX-License-Identifier: MIT
#include "hooks.hpp"
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <iterator>
#include <limits>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

using V = std::vector<double>;
static_assert(sizeof(double) == 8 && std::numeric_limits<double>::is_iec559);
void check(bool valid, const char* name) {
    if (!valid) throw std::runtime_error(name);
}
void near(double actual, double expected, const char* name) {
    check(std::abs(actual - expected) <= 2e-12 * (1 + std::abs(expected)), name);
}

namespace {
double sum(const V& v) { return std::accumulate(v.begin(), v.end(), 0.0); }
std::uint64_t bits(double x) {
    std::uint64_t result;
    std::memcpy(&result, &x, sizeof x);
    return result;
}

// One head, fixed history, two-dimensional queries/keys and scalar values.
struct Token { double x, y, value; };
const std::array<Token, 7> tokens{{
    {1, 0, 1}, {0, 1, -2}, {1, -1, 3}, {2, 1, 7},
    {-1, 2, -4}, {0, 0, 2}, {0.5, 0.25, 0.125}
}};
using Ids = std::vector<int>;
V attention(const Ids& order, bool isolated) {
    Ids seq{0,1};
    seq.insert(seq.end(), order.begin(), order.end());
    V result;
    for (std::size_t i = 2; i < seq.size(); ++i) {
        const auto q = tokens[seq[i]];
        V logits, values;
        for (std::size_t j = 0; j < seq.size(); ++j) {
            if (!(isolated ? j < 2 || j == i : j <= i)) continue;
            const auto key = tokens[seq[j]];
            logits.push_back((q.x*key.x + q.y*key.y) / std::sqrt(2.0));
            values.push_back(key.value);
        }
        const double peak = *std::max_element(logits.begin(), logits.end());
        double numerator = 0, denominator = 0;
        for (std::size_t j = 0; j < logits.size(); ++j) {
            const double w = std::exp(logits[j] - peak);
            numerator += w * values[j];
            denominator += w;
        }
        result.push_back(numerator / denominator);
    }
    return result;
}
void test_attention() {
    Ids order{2,3,4,5,6};
    unsigned compared = 0;
    do {
        for (std::size_t n = 1; n <= order.size(); ++n) {
            Ids batch(order.begin(), order.begin()+n);
            const auto results = attention(batch, true);
            for (std::size_t i = 0; i < n; ++i) {
                const double solo = attention({batch[i]}, true).front();
                check(std::isfinite(solo) && bits(results[i]) == bits(solo), "isolated attention");
                ++compared;
            }
        }
    } while (std::next_permutation(order.begin(), order.end()));
    near(attention({5}, true)[0], 1.0/3, "uniform logits");
    near(attention({3,5}, false)[1], 2, "causal prefix");
    check(bits(attention({5,3}, false)[0]) != bits(attention({3,5}, false)[1]), "causal control");
    std::cout << "Attention " << compared << " comparisons at 0 ULP, causal control differs\n";
}

using Graph = std::vector<std::vector<std::size_t>>;
struct Round { V next; double distributed, diff; };
Round step(const Graph& graph, const V& m, const V& teleport, double a = 0.2) {
    check(m.size()==graph.size() && m.size()==teleport.size(), "graph dimensions");
    V flow(m.size());
    for (std::size_t i=0; i<m.size(); ++i) {
        for (auto dest : graph[i]) flow.at(dest) += m[i] / graph[i].size();
    }
    const double d = sum(flow);
    double diff = 0;
    for (std::size_t j=0; j<m.size(); ++j) {
        const double p = teleport[j];
        flow[j] = flow[j]*(1-a) + (p*a + p*(1-d)*(1-a));
        diff += std::abs(flow[j]-m[j]);
    }
    near(1-sum(flow), (1-sum(teleport))*(1-(1-a)*d), "loss identity");
    return {flow,d,diff};
}
double score(double m) {
    return std::clamp(m <= 0 ? 0.0 : 165.2 + 7.07*std::log(m), 0.0, 100.0);
}
struct Metrics { std::size_t rows; double mass; std::size_t vit, high; };
Metrics metrics(const V& m) {
    Metrics r{m.size(),sum(m),0,0};
    for (double x : m) { r.vit += score(x)>=55; r.high += score(x)>=90; }
    return r;
}
bool relative(std::size_t x, std::size_t old) {
    return old == 0 ? x == 0 : std::abs(double(x)/double(old)-1) <= 0.05;
}
bool passes(Metrics m, std::optional<Metrics> prev = {}) {
    return m.mass >= 0.99 && m.mass <= 1.005 &&
        (!prev || (relative(m.rows,prev->rows) && relative(m.vit,prev->vit)));
}
void test_graph() {
    const Graph g{{1},{}};
    V m{0.5,0.5};
    auto first = step(g,m,{1,0});
    near(first.distributed,0.5,"sink");
    near(first.next[0],0.6,"jump plus missing");
    near(first.diff,0.2,"L1");
    near(step(g,first.next,{1,0}).next[0],0.52,"second round");
    unsigned rounds = 0;
    for (; rounds < 50;) {
        const auto out = step(g,m,{1,0});
        ++rounds;
        near(sum(out.next),1,"mass");
        m = out.next;
        if (out.diff <= 0.001) break;
    }
    check(rounds == 25, "iteration stop");
    near(step({{1,1,0},{}},{1,0},{1,0},0).next[1],2.0/3,"multiplicity");
    // Uniform ticket for key 0. All engagement points to a third, off-graph key.
    const V premium{1,0,0}, engagement{0,0,1};
    V restricted;
    for (std::size_t i=0; i<g.size(); ++i)
        restricted.push_back((premium[i]+engagement[i])/2);
    auto leak = step(g,{0.5,0.5},restricted);
    near(leak.next[0],0.3,"jump on graph");
    near(leak.next[1],0.4,"edge contribution");
    near(sum(leak.next),0.7,"off-graph loss");
    near(sum(step({{1},{0}},leak.next,restricted).next),0.78,"all mass redistributed");
    near(sum(step(g,{0.5,0.5},{0,0}).next),0.4,"no weights");
    near(step({{0},{}},{1,0},{0,1},2).next[0],-1,"unbounded jump");
    // Exhaust all directed three-node simple graphs with a nonempty edge set.
    // Avoid assuming semantics for an absent distributed aggregate.
    for (unsigned mask=1; mask<512; ++mask) {
        Graph edges(3);
        for (unsigned bit=0; bit<9; ++bit)
            if (mask & (1u<<bit)) edges[bit/3].push_back(bit%3);
        for (double a : {0.0,0.2,1.0}) {
            V mass{0.25,0.25,0.5};
            for (int i=0; i<5; ++i) {
                double sinks=0;
                for (std::size_t j=0; j<3; ++j) if (edges[j].empty()) sinks+=mass[j];
                auto r=step(edges,mass,{0.25,0.5,0.25},a);
                near(r.distributed+sinks,1,"graph partition");
                near(sum(r.next),1,"teleport conservation");
                mass=r.next;
            }
        }
    }
    check(!passes(metrics(leak.next)) && passes(metrics(m)), "mass gate");
    check(passes({10,0.99,1,0}) && passes({10,1.005,1,0}), "gate endpoints");
    check(!passes({10,1,1,0},Metrics{10,1,0,0}) && relative(0,0), "zero baseline");
    for (int count : {19,21}) {
        check(20*std::abs(count-20)==20,"exact five percent");
        check(std::abs(double(count)/20-1)>0.05,"rounded five percent");
    }
    check(!relative(19,20) && !relative(21,20) && relative(20,20), "binary64 delta");
    check(!passes(metrics({std::numeric_limits<double>::quiet_NaN()})), "nonfinite mass");
    near(score(1),100,"saturation");
    near(score(-1),0,"negative mass");
    near(score(std::exp(-15)),59.15,"log slope");
    std::cout << "Graph " << rounds << " rounds, total 0.7 for restricted support, gates OK\n";
}

V top(V x, std::size_t k) {
    std::vector<std::size_t> ids(x.size());
    std::iota(ids.begin(),ids.end(),0);
    std::stable_sort(ids.begin(),ids.end(),[&](auto i, auto j){ return x[i]>x[j]; });
    for (std::size_t i=0; i<ids.size(); ++i)
        if (i>=k || x[ids[i]]<=0) x[ids[i]]=0;
    return x;
}
double dot(const V& x, const V& y) {
    return std::inner_product(x.begin(),x.end(),y.begin(),0.0);
}
double norm(const V& x) { return std::sqrt(dot(x,x)); }
V unit(V x) {
    const auto r = norm(x);
    if (r>0) for (double& a : x) a /= r;
    return x;
}
V sub(V x, const V& y) {
    for (std::size_t i=0; i<x.size(); ++i) x[i]-=y[i];
    return x;
}
void test_sparse() {
    unsigned cases = 0;
    // All nonnegative three-coordinate vectors over {0,1,2}, including ties.
    std::vector<V> vectors;
    for (int i=0; i<27; ++i) vectors.push_back({double(i%3),double(i/3%3),double(i/9)});
    for (const V& x : vectors) for (const V& y : vectors)
        for (int k=0; k<=3; ++k) for (int l=0; l<=3; ++l) {
            const V u = top(x,k), v = top(y,l);
            const double dx = norm(sub(x,u)), dy = norm(sub(y,v));
            near(dx*dx+dot(u,u),dot(x,x),"tail energy");
            check(std::abs(dot(x,y)-dot(u,v))<=dx*norm(y)+norm(u)*dy+1e-12,"Cauchy-Schwarz");
            if (norm(u)>0) {
                near(norm(unit(u)),1,"unit length");
                check(norm(x)*norm(sub(unit(x),unit(u)))<=2*dx+1e-12,"normalization stability");
            }
            ++cases;
        }
    check(top({2,2,1},1)==V({2,0,0}),"tie order");
    const V q{1,0}, candidate{3,4};
    V seen = candidate;
    for (std::size_t i=0; i<q.size(); ++i) if (q[i]==0) seen[i]=0;
    near(dot(unit(q),unit(candidate)),0.6,"full cosine");
    near(dot(unit(q),unit(seen)),1,"observed cosine");
    const float tiny = 1e-30f;
    check(std::isinf(tiny/std::sqrt(tiny*tiny)), "float square underflow");
    check(std::isnan(0.0/std::sqrt(dot({0},{0}))),"zero norm");
    std::cout << "Sparse geometry " << cases << " pairs and cutoffs OK\n";
}

using Sample = std::pair<double,int>;
using Samples = std::vector<Sample>;
std::optional<std::pair<double,double>> interval(const V& grid, double x) {
    auto lo = std::lower_bound(grid.begin(),grid.end(),x);
    auto hi = std::upper_bound(grid.begin(),grid.end(),x);
    if (lo==grid.begin() || hi==grid.end()) return {};
    return std::make_pair(*std::prev(lo),*hi);
}
double fraction(const Samples& data, double l, double r) {
    int pos=0, total=0;
    for (auto [x,y] : data) if (l<=x && x<r) { ++total; pos += (y==1); }
    return total ? double(pos)/total : r;
}
// Pool adjacent violations, keeping every sample's contribution at tied scores.
struct Block { double lo, hi, total; int n; double mean() const { return total/n; } };
std::vector<Block> fit(Samples data, const V& grid) {
    std::sort(data.begin(),data.end());
    std::vector<Block> blocks;
    for (const auto& sample : data) {
        const double x=sample.first;
        const auto bounds=interval(grid,x);
        if (!bounds) throw std::domain_error("missing strict threshold");
        Block b{x,x,fraction(data,bounds->first,bounds->second),1};
        while (!blocks.empty() && (blocks.back().hi==x || blocks.back().mean()>b.mean())) {
            const Block a=blocks.back();
            blocks.pop_back();
            b={a.lo,b.hi,a.total+b.total,a.n+b.n};
        }
        blocks.push_back(b);
    }
    return blocks;
}
double predict(const std::vector<Block>& blocks, double x) {
    check(!blocks.empty(),"empty fit");
    auto prev=blocks.front();
    for (auto b : blocks) {
        if (x<=b.hi) {
            if (x>=b.lo || b.lo==blocks.front().lo) return b.mean();
            return prev.mean()+(x-prev.hi)/(b.lo-prev.hi)*(b.mean()-prev.mean());
        }
        prev=b;
    }
    return prev.mean();
}
void test_calibration() {
    const V grid{0,0.5,1};
    for (double x : {0.0,1.0,-0.1,1.1}) {
        bool missing = false;
        try { (void)fit({{x,1}},grid); } catch (const std::domain_error&) { missing=true; }
        check(missing,"strict endpoints");
    }
    check(interval(grid,0.5)==std::make_pair(0.0,1.0),"interior tie");
    const Samples data{{0.25,1},{0.5,0},{0.75,0}};
    near(fraction(data,0,0.5),1,"left target");
    near(fraction(data,0.5,1),0,"right target");
    near(fraction(data,0,1),1.0/3,"pooled tie");
    near(fraction({},0,0.5),0.5,"empty bin");
    near(predict(fit(data,grid),0.5),4.0/9,"isotonic pooling");
    auto rising=fit({{0.25,0},{0.75,1}},grid);
    near(predict(rising,0.5),0.5,"interpolation");
    near(predict(rising,-1),0,"clip low");
    near(predict(rising,2),1,"clip high");
    for (int labels=0; labels<16; ++labels) {
        auto model=fit({{0.25,labels&1},{0.5,(labels>>1)&1},
                        {0.5,(labels>>2)&1},{0.75,(labels>>3)&1}},grid);
        double last=0;
        for (int i=-10; i<=110; ++i) {
            double p=predict(model,i/100.0);
            check(last<=p && p<=1,"isotonic range and order");
            last=p;
        }
    }
    std::cout << "Calibration strict endpoints, pooling and clipped predictions OK\n";
}
void test_stats() {
    struct Stats {
        int hi = std::numeric_limits<int>::lowest();
        int lo = std::numeric_limits<int>::max();
        std::pair<int,int> batch(int x, int y) {
            hi = std::max({hi,x,y});
            lo = std::min({lo,x,y});
            const auto result = std::make_pair(hi,lo);
            hi = lo = 0;
            return result;
        }
    } stats;
    check(stats.batch(7,9)==std::make_pair(9,7), "initial extrema");
    check(stats.batch(7,9)==std::make_pair(9,0), "reset extrema");
    check(stats.batch(-7,-9)==std::make_pair(0,-9), "reset negative extrema");
    const auto flush=[](int& n) { return n>0 ? std::exchange(n,0) : 0; };
    int n=-3;
    check(flush(n)==0 && n==-3,"signed filter");
    n+=5;
    check(flush(n)==2 && !n,"signed carry");
    std::cout << "Aggregation reset and carry OK\n";
}
} // namespace

int main() {
    try {
        test_attention();
        test_graph();
        test_sparse();
        test_calibration();
        test_stats();
        test_ranking();
        test_pipeline();
        test_policy();
    } catch (const std::exception& e) {
        std::cerr << "FAIL " << e.what() << '\n';
        return 1;
    }
}
