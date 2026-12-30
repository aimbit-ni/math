// SPDX-License-Identifier: MIT
// Host port of glimmer_runner.cu:361-408. Only the launch/storage qualifiers,
// min qualification and the plan's host container differ.
#pragma once
#include "additive_cvec.hpp"
namespace d {
constexpr int MAX_TREE_N = 16;
struct TreePlan { int count; int parent[16]; int ids[16]; };
}
inline void fill_glimmer_tree_row_scales(const tundra::core::ReasoningGateSnapshot* g,
                                             const d::TreePlan* plan,
                                             float* out_scales){
    tundra::core::ReasoningGateSnapshot states[d::MAX_TREE_N];
    const int n=std::min(plan->count,d::MAX_TREE_N);
    if(n<=0)return;
    states[0]=*g;
    if(!states[0].enabled||states[0].active_alpha==0.f){
        for(int r=0;r<n;++r)out_scales[r]=0.f;
        return;
    }
    if(states[0].gate_mode==static_cast<int>(tundra::core::CvecGateMode::Always)){
        for(int r=0;r<n;++r)out_scales[r]=states[0].active_alpha;
        return;
    }
    auto eval_scale = [](const tundra::core::ReasoningGateSnapshot& st) -> float {
        if (!st.in_reasoning) return 0.f;
        if (st.t_ramp <= 0) return (st.t_think >= st.t_start) ? st.active_alpha : 0.f;
        if (st.t_think <= st.t_start) return 0.f;
        const int dt = st.t_think - st.t_start;
        const float rf = (dt >= st.t_ramp) ? 1.f : (static_cast<float>(dt) / static_cast<float>(st.t_ramp));
        return st.active_alpha * rf;
    };
    out_scales[0]=eval_scale(states[0]);
    for(int r=1;r<n;++r){
        const int p=int(plan->parent[r]);
        tundra::core::ReasoningGateSnapshot s=states[(p>=0&&p<r)?p:0];
        const int tok=plan->ids[r];
        if(tok==tundra::core::kMuseStartId){
            s.in_header=1;s.hdr_prev=-1;s.hdr_cur=-1;s.in_reasoning=0;
        }else if(tok==tundra::core::kMuseMessageId){
            if(s.in_header){
                s.in_reasoning=((s.hdr_prev==tundra::core::kMuseSpaceToId||
                                 s.hdr_prev==tundra::core::kMuseToId)&&
                                s.hdr_cur==tundra::core::kMuseEqSelfId)?1:0;
                s.in_header=0;
            }
        }else if(tok==s.close_id||tok==tundra::core::kMuseEomId||tok==tundra::core::kMuseEotId){
            s.in_reasoning=0;s.in_header=0;
        }else if(s.in_header){
            s.hdr_prev=s.hdr_cur;s.hdr_cur=tok;
        }else if(s.in_reasoning){
            ++s.t_think;
        }
        states[r]=s;
        out_scales[r]=eval_scale(s);
    }
}
