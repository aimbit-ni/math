// SPDX-License-Identifier: MIT
#include "hooks.hpp"
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>

namespace {
static_assert(sizeof(float) == 4 && std::numeric_limits<float>::is_iec559);
constexpr double eps = 1e-6;

// Equal logits and a live, contiguous prefix. The inference history loop
// visits complete tiles. Only the subsequent candidate loop uses the diagonal.
double mean_row(const std::vector<double>& values, unsigned context, unsigned row, bool tiled) {
    const unsigned end = tiled ? ((context + 127) / 128) * 128 : context;
    unsigned count = 0;
    double sum = 0;
    for (unsigned k = 0; k < values.size(); ++k) {
        if (k < end || k == row) {
            sum += values[k];
            ++count;
        }
    }
    return sum / count;
}

void mixed_tile() {
    for (unsigned context : {64,126,128}) {
        std::vector<double> v(context == 128 ? 256 : 128);
        const unsigned last = v.size() - 1;
        for (unsigned row : {0u,last}) {
            v[last-1] = 0;
            near(mean_row(v,context,row,true),0,"empty signal");
            v[last-1] = 128;
            near(mean_row(v,context,row,false),0,"history plus self");
            near(mean_row(v,context,row,true),context == 128 ? 0 : 1,"last history tile");
        }
    }
}

double quality(double theta) {
    const double t = std::clamp(theta,0.0,1-eps);
    return std::exp(t/(2*(1-t)));  // score/max_score = 1
}

double similarity(double dot, double nx, double ny) {
    return nx*ny > eps ? dot/(nx*ny) : 0;
}

// Residual for the second member of an equal-quality pair.
double pivot(double q, double cosine) {
    const double diagonal = q*q;
    const double projection = diagonal*cosine/std::sqrt(diagonal);
    return diagonal - projection*projection;
}

void dpp() {
    const double tiny = 1.0/2048;
    const std::array<double,3> x{tiny,tiny,1};
    double s[3][3]{};
    for (unsigned i=0; i<3; ++i)
        for (unsigned j=0; j<3; ++j)
            s[i][j] = i==j ? 1 : similarity(x[i]*x[j],x[i],x[j]);
    const double a=s[0][1], b=s[0][2], c=s[1][2];
    check(a==0 && b==1 && c==1,"pairwise cutoff");
    near(1+2*a*b*c-a*a-b*b-c*c,-1,"indefinite similarity");
    check(pivot(quality(0.65),a)>eps,"tiny duplicates survive");

    // The dot is exact for [1,2], while the cached norm is rounded to binary32.
    const double norm = std::sqrt(1.0f+2.0f*2.0f);
    const double cosine = similarity(5,norm,norm);
    near(cosine,0.999999970635589,"rounded cosine");
    const double low = pivot(quality(0.65),cosine);
    near(low,3.76182149e-7,"low residual");
    check(low<=eps && pivot(quality(0.9),cosine)>eps,"duplicate cutoff crossing");
    check(std::abs(pivot(quality(0.9),1))<eps,"unit cosine control");
    check(std::isinf(quality(1)) && std::isfinite(quality(0.9)),"quality overflow");
}

std::vector<double> centered(std::vector<double> seconds) {
    const double mean = std::accumulate(seconds.begin(),seconds.end(),0.0)/seconds.size();
    for (auto& x : seconds) x -= mean;
    return seconds;
}
} // namespace

void test_ranking() {
    mixed_tile();
    dpp();
    const auto score = [](double vqv) { return (2.0 + 0.0*vqv) + 0.001; };
    near(score(1),2.001,"finite gated term");
    check(std::isnan(score(std::numeric_limits<double>::quiet_NaN())),"zero-weight NaN");
    check(centered({10})==std::vector<double>{0} &&
          centered({10,30})==std::vector<double>{-10,10},"finite batch centering");
    std::cout << "Mixed tiles, DPP determinant -1, duplicate pivots, overflow and value heads OK\n";
}
