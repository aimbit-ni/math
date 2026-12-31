# Kernel Identifiability, Adapter Stitching, and Weight-Space Gauge Quotients for the Platonic Representation Hypothesis (`PlatonicRep`)

Finite-dimensional linear algebra behind the Platonic Representation Hypothesis of [Huh, Cheung, Wang and Isola (arXiv:2405.07987)](https://arxiv.org/abs/2405.07987), formalized in Lean 4 `v4.33.1` with Mathlib. The library contains **953 verified proofs**: 60 public theorems and 893 private helper lemmas. All proofs use only standard Lean axioms, with no `sorry`, `admit`, `native_decide` or `bv_decide`.

A representation is a map $f : \alpha \to \mathbb{R}^d$ on an arbitrary, possibly infinite input type $\alpha$, with kernel $K_f(x, y) = \langle f(x), f(y) \rangle$. The theorems state when equal kernels, shared tasks, contrastive optimality or anchor data determine a representation up to an orthogonal map. The counterexamples show what fails when one of the hypotheses is dropped.

> **Scope note:** Every result is a statement about the exact models given in the Lean source. The library does not prove that trained networks converge, and it makes no claim about particular models or datasets.

## Module Overview

| Module | Public | Private | Scope |
|---|---:|---:|---|
| [`PlatonicRep/KernelIsometry.lean`](PlatonicRep/KernelIsometry.lean) | **15** | 275 | Recovery of a unique orthogonal map from equal kernels, double centering, range and invariance of linear CKA |
| [`PlatonicRep/MultitaskPMI.lean`](PlatonicRep/MultitaskPMI.lean) | **14** | 207 | Multitask identifiability, whitening, binary NCE optimum, PMI kernels and nuisance terms |
| [`PlatonicRep/AdapterTransfer.lean`](PlatonicRep/AdapterTransfer.lean) | **9** | 221 | Exact and approximate adapter transfer, orthogonal Procrustes, anchor starvation |
| [`PlatonicRep/ThetaWeightSpace.lean`](PlatonicRep/ThetaWeightSpace.lean) | **9** | 63 | Permutation and orthogonal gauge symmetries, midpoint collapse, canonical heads and expert merging |
| [`PlatonicRep/ViewTopology.lean`](PlatonicRep/ViewTopology.lean) | **13** | 127 | Mutual-kNN overlap, monotone distance warps, ordinal agreement without isometry |
| **Total** | **60** | **893** | **953 source proofs** |

Each module is self-contained and repeats the few definitions it needs, such as `Rep` and `repKernel`, in its own namespace. [`Axioms.lean`](Axioms.lean) contains exactly one `#print axioms` check for each of the 60 exported theorems. The compiled environment holds 1,053 `TheoremVal` constants, because Lean generates further auxiliary theorems from the 953 source proofs.

## Key Mathematical Results & Counterexamples

### Kernel identifiability and CKA

Let $K_f = K_g$ on all of $\alpha$, with equal feature dimension $d$, and let $a_1, \dots, a_d$ be anchors whose feature matrix under $f$ is invertible. Then exactly one orthogonal matrix $Q$ satisfies $g(x) = Q f(x)$ for every input $x$ (`KernelIsometry.platonic_identifiability`). The proof gives it explicitly: $Q = G_a^{-1} F_a$, where the rows of $F_a$ and $G_a$ are the anchor features of $f$ and $g$.

For samples of size $n > 0$, linear CKA of two Gram matrices lies in $[0, 1]$, also for different modalities and feature dimensions (`cka_gram_mem_unit_interval`). It equals $1$ between $f$ and $c\,Q f + b$ for $c \ne 0$ and orthogonal $Q$, provided the centered Gram matrix has positive Frobenius norm (`cka_similarity_eq_one`). It is not invariant under $\mathrm{GL}_d$: the stretch $\mathrm{diag}(1, 2)$ applied to the four points $\pm e_1, \pm e_2$ gives a value strictly below $1$ (`cka_stretch_lt_one`, `cka_not_gl_invariant`).

### Multitask training and whitening

Suppose $f$ and $g$ solve the same linear tasks $x \mapsto \langle u_k, z(x) \rangle$ of a world state $z$ exactly. All three maps have dimension $d$, the task matrix $U$ has invertible $U^\top U$, and $z$ has $d$ spanning anchors. Then $g = A f$ for an invertible matrix $A$ (`MultitaskPMI.multitask_linear_identifiability`). If both models also have the second moment $c\,I$ with $c > 0$ on one common sample, any such linear relation is orthogonal (`whitening_forces_orthogonal`) and the kernels agree on all inputs (`multitask_whitened_convergence`).

Both hypotheses matter. With tasks that read a single world coordinate, two models solve every task, yet no invertible map relates them (`task_rank_disunion_nogo`). Without whitening, an invertible relation can change the kernel (`linear_equivalence_without_whitening_nogo`).

This route differs from the theorem of [Balestriero and LeCun (arXiv:2610.39302)](https://arxiv.org/abs/2610.39302) on joint-embedding predictive architectures, which assumes that minimizers are unique up to rotation. [Li (arXiv:2611.16182)](https://arxiv.org/abs/2611.16182) argues that, for same-state pairs under a hard-whitening population objective, this premise is unsatisfiable when the feature dimension is below $d_z - 1$, where $d_z$ is the number of world states. [Xu (arXiv:2611.12137)](https://arxiv.org/abs/2611.12137) gives counterexamples to it for soft Gaussian regularization. The theorems here do not use that premise. They assume exact task solutions, spanning tasks and exact whitening instead, and they do not settle the dispute.

### Contrastive optimum and realizability

For positive weights $p, q$ the pairwise binary NCE risk

```math
\ell(s) = p \log(1 + e^{-s}) + q \log(1 + e^{s})
```

is minimal at the log-odds score $s = \log(p / q)$ (`ncePairLoss_min`), and no other score attains the minimum (`ncePairLoss_eq_min_iff`). With $k > 0$ negatives per positive and strictly positive probabilities, an encoder that is optimal at every pair has the kernel $\log \frac{P(z, z')}{k P(z) P(z')}$ (`pairOptimal_kernel_eq_pmi`). Two such encoders of different modalities, each reading the world state through a bijection, therefore share one kernel on world states (`cross_modal_pmi_convergence`).

Such an encoder need not exist. If $P(z, z) < k P(z)^2$ for some state $z$, no encoder of any finite dimension is optimal at every pair, because an inner-product kernel is nonnegative on the diagonal (`pairOptimal_unrealizable`). This concerns the kernel without an additive offset. Huh et al. allow a constant offset and give a smoothness condition under which the shifted kernel is positive semidefinite (Proposition F.1 of arXiv:2405.07987v5), so the result marks where that offset is needed and does not contradict them.

If a modality carries an independent nuisance variable, the optimal score is the sum of the world term and a nuisance term (`pmiScore_product`). An optimal encoder has the world kernel at a pair if and only if the nuisance factorizes at that pair (`bad_view_kernel_eq_world_iff`).

### Adapter transfer and anchor starvation

With equal kernels and $d$ spanning anchors, a linear adapter that fits the anchors exactly is orthogonal and exact on every input (`AdapterTransfer.anchor_adapter_isOrthogonal`, `zero_shot_transfer`). Affine heads of one model can then be pulled back to the other (`skill_transplant`).

The approximate version assumes an orthogonal $Q$ with $\lVert g(u) - Q f(u) \rVert \le \varepsilon$ for all $u$ and an adapter $W$ with anchor residuals at most $\delta$. For an input with the expansion $f(x) = \sum_i c_i f(a_i)$, `quantitative_transfer` proves

```math
\lVert W f(x) - g(x) \rVert \le \varepsilon + (\delta + \varepsilon) \sum_i |c_i| .
```

A downstream function with Lipschitz constant $L$ multiplies the bound by $L$ (`quantitative_skill_transfer`). Given a singular value decomposition $U \Sigma V^\top$ of the cross-covariance, $U V^\top$ minimizes the squared stitching loss among orthogonal adapters (`procrustes_optimal`).

Spanning anchors are necessary. Take $g = f$ and a unit vector $e$ orthogonal to all anchor features. The Householder reflection $H = I - 2 e e^\top$ is orthogonal and fits every anchor exactly. For every input with $f(x) = c\,e$ and real $c \ne 0$, its error is positive and equals $2 \lVert f(x) \rVert$ (`anchor_rank_deficiency_ood_catastrophe`). A two-point instance refutes transfer from equal kernels and a perfect orthogonal anchor fit alone (`transfer_without_spanning_anchors_nogo`).

### Weight-space gauge symmetries and merging

Permuting hidden neurons, for any activation, and orthogonal changes of the hidden frame leave both the function and the hidden kernel unchanged (`ThetaWeightSpace.mlpEval_perm_invariant`, `mlpHidden_kernel_perm_invariant`, `netEval_gauge_invariant`, `repKernel_gauge_invariant`). Averaging raw weights does not respect these symmetries:

- Every linear head on a backbone with some nonzero output has a gauge copy with the same function and kernel, such that the midpoint of the two heads outputs zero on any backbone (`naive_weight_merge_collapse_nogo`).
- A concrete ReLU network with two hidden neurons and its neuron-swapped copy compute the same function, but the network with averaged weights is identically zero (`relu_neuron_swap_merge_nogo`).

Transport into a common frame (`theta`) removes the ambiguity. If $h_2 = Q h_1$, $h_1$ has $d$ spanning anchors and both networks compute the same function, the transported head satisfies $W_2 Q = W_1$ (`theta_canonical_head_unique`). Spanning features are necessary (`canonical_head_needs_spanning_nogo`). Under $h_2 = Q h_1$ alone, the merged head $(1 - t) W_1 + t W_2 Q$ on the single backbone $h_1$ equals the weighted output ensemble of both experts (`hive_single_backbone_merge`). The Lean statements of `theta_canonical_head_unique` and `hive_single_backbone_merge` list orthogonality of $Q$ as a hypothesis, but their proofs do not need it.

### Neighborhood order versus metric scale

If one distance function is a strictly monotone function of another, all comparisons, rank counts and ordinal neighborhoods agree (`ViewTopology.isCloserThan_warp_iff`, `rankCount_warp`, `knnSet_warp`). The mutual-kNN overlap is then $1$ whenever the neighborhood has exactly $k > 0$ points, that is, without a tie at the border (`mutualKnn_warp_eq_one`).

The converse direction fails for metric agreement. The point sets $\lbrace 0, 1, 3 \rbrace$ and $\lbrace 0, 1, 4 \rbrace$ on a line agree on every comparison of pairwise distances, but no positive factor matches the squared distances, no similarity maps one set to the other, and linear CKA is strictly between $0$ and $1$ (`ordinal_alignment_without_isometry`, `line_cka_lt_one`). The simpler pair $\lbrace 0, 1, 2 \rbrace$ and $\lbrace 0, 1, 3 \rbrace$ does not work, because a tie in the first set is broken in the second (`tie_breaks_ordinal_agreement`).

[Gröger, Wen and Brbić (arXiv:2602.14486)](https://arxiv.org/abs/2602.14486) report that, after calibration, global spectral similarity across modalities largely disappears while local neighborhood similarity remains. The example shows that these two kinds of measure can disagree. It does not reproduce their calibration or their data.

## Verification

Run from the collection root with the pinned Lean toolchain and Python 3.11 or later.

```bash
lake exe cache get
lake build PlatonicRep
bash scripts/verify_all.sh entries/platonic-representations
```

## Open Directions

- **Training dynamics:** The theorems start from exact optima or exact task solutions. Conditions under which stochastic gradient descent on a non-convex loss reaches such points are open here.
- **Partial observability:** `cross_modal_pmi_convergence` assumes bijective observation maps. Extend it to modalities that observe only part of the world state or observe it with noise.
- **Finite samples:** Replace exact kernels, exact whitening and population-level optimality by empirical versions with concentration rates, and propagate them through `quantitative_transfer`.
- **Deep networks:** Extend the gauge results from one hidden layer to simultaneous activation matching across all layers, as in [Git Re-Basin (arXiv:2209.04836)](https://arxiv.org/abs/2209.04836).

## Citation

```bibtex
@misc{ioannidis2026platonicrep,
  author       = {Ioannidis, Nikolaos},
  title        = {Kernel Identifiability, Adapter Stitching, and Weight-Space Gauge Quotients for the {Platonic} Representation Hypothesis},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/platonic-representations}}
}
```
