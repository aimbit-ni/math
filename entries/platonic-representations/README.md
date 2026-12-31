# Kernel Identifiability, Adapter Stitching, and Weight-Space Gauge Quotients for the Platonic Representation Hypothesis (`PlatonicRep`)

Finite-dimensional linear algebra behind the Platonic Representation Hypothesis of [Huh, Cheung, Wang and Isola (arXiv:2405.07987)](https://arxiv.org/abs/2405.07987), formalized in Lean 4 `v4.33.1` with Mathlib. The library contains **1325 verified proofs**: 100 public theorems and 1225 private helper lemmas. All proofs use only standard Lean axioms, with no `sorry`, `admit`, `native_decide` or `bv_decide`.

A representation is a map $f : \alpha \to \mathbb{R}^d$ on an arbitrary, possibly infinite input type $\alpha$, with kernel $K_f(x, y) = \langle f(x), f(y) \rangle$. The theorems state when equal kernels, shared tasks, contrastive optimality or anchor data determine a representation up to an orthogonal map. The counterexamples show what fails when one of the hypotheses is dropped.

> **Scope note:** Every result is a statement about the exact models given in the Lean source. The library does not prove that trained networks converge, and it makes no claim about particular models or datasets.

## Module Overview

| Module | Public | Private | Scope |
|---|---:|---:|---|
| [`PlatonicRep/Basic.lean`](PlatonicRep/Basic.lean) | **9** | 19 | Shared definitions, degenerate cases of centering and CKA, norm inequalities |
| [`PlatonicRep/KernelIsometry.lean`](PlatonicRep/KernelIsometry.lean) | **15** | 230 | Recovery of a unique orthogonal map from equal kernels, double centering, range and invariance of linear CKA |
| [`PlatonicRep/MultitaskPMI.lean`](PlatonicRep/MultitaskPMI.lean) | **19** | 200 | Multitask identifiability, whitening, binary NCE optimum, observable laws, PMI kernels and nuisance terms |
| [`PlatonicRep/AdapterTransfer.lean`](PlatonicRep/AdapterTransfer.lean) | **9** | 194 | Exact and approximate adapter transfer, orthogonal Procrustes, anchor starvation |
| [`PlatonicRep/ThetaWeightSpace.lean`](PlatonicRep/ThetaWeightSpace.lean) | **14** | 177 | Gauge symmetries of plain and gated networks, midpoint collapse, canonical heads, expert and multi-adapter merging |
| [`PlatonicRep/ViewTopology.lean`](PlatonicRep/ViewTopology.lean) | **24** | 347 | Mutual-kNN overlap, monotone distance warps, ordinal agreement without isometry and with vanishing CKA |
| [`PlatonicRep/ProtocolAndSuperposition.lean`](PlatonicRep/ProtocolAndSuperposition.lean) | **10** | 58 | Spectral mode-gain interpolation between whitening and ridge, skip-stream residual illusions, zero-factor saddle traps and superposition nullspaces |
| **Total** | **100** | **1225** | **1325 source proofs** |

All modules import [`PlatonicRep/Basic.lean`](PlatonicRep/Basic.lean), which holds the single definition of `Rep`, `repKernel`, `repDistSq`, `gramMatrix`, `cka` and the other shared notions. Results of different modules therefore speak about the same objects. The former names, such as `KernelIsometry.cka`, remain available as aliases. [`Axioms.lean`](Axioms.lean) contains exactly one `#print axioms` check for each of the 100 exported theorems. Companion empirical measurements and synthetic protocol tests are documented in [`EMPIRICAL_VERIFICATION.md`](EMPIRICAL_VERIFICATION.md) and [`verify/`](verify/). Code, topic splits and saved results of the measurements are in [`benchmarks/`](benchmarks/README.md).

## Key Mathematical Results & Counterexamples

### Kernel identifiability and CKA

Let $K_f = K_g$ on all of $\alpha$, with equal feature dimension $d$, and let $a_1, \dots, a_d$ be anchors whose feature matrix under $f$ is invertible. Then exactly one orthogonal matrix $Q$ satisfies $g(x) = Q f(x)$ for every input $x$ (`KernelIsometry.platonic_identifiability`). The proof gives it explicitly: $Q = G_a^{-1} F_a$, where the rows of $F_a$ and $G_a$ are the anchor features of $f$ and $g$.

Linear CKA of two Gram matrices lies in $[0, 1]$, also for different modalities and feature dimensions (`cka_gram_mem_unit_interval`). It equals $1$ between $f$ and $c\,Q f + b$ for $c \ne 0$ and orthogonal $Q$, provided $n > 0$ and the centered Gram matrix has positive Frobenius norm (`cka_similarity_eq_one`). Without that condition the formula reads $0/0$, which is $0$ in Mathlib: for at most one sample point, and for a constant feature map, the centered Gram matrix vanishes and CKA is $0$ (`centerMatrix_eq_zero_of_le_one`, `centerMatrix_gram_const`, `cka_eq_zero_of_center_left`). It is not invariant under $\mathrm{GL}_d$: the stretch $\mathrm{diag}(1, 2)$ applied to the four points $\pm e_1, \pm e_2$ gives a value strictly below $1$ (`cka_stretch_lt_one`, `cka_not_gl_invariant`).

### Multitask training and whitening

Suppose $f$ and $g$ solve the same linear tasks $x \mapsto \langle u_k, z(x) \rangle$ of a world state $z$ exactly. All three maps have dimension $d$, the task matrix $U$ has invertible $U^\top U$, and $z$ has $d$ spanning anchors. Then $g = A f$ for an invertible matrix $A$ (`MultitaskPMI.multitask_linear_identifiability`). If both models also have the second moment $c\,I$ with $c > 0$ on one common sample, any such linear relation is orthogonal (`whitening_forces_orthogonal`) and the kernels agree on all inputs (`multitask_whitened_convergence`).

Both hypotheses matter. With tasks that read a single world coordinate, two models solve every task, yet no invertible map relates them (`task_rank_disunion_nogo`). Without whitening, an invertible relation can change the kernel (`linear_equivalence_without_whitening_nogo`).

This route differs from the theorem of [Balestriero and LeCun (arXiv:2610.39302)](https://arxiv.org/abs/2610.39302) on joint-embedding predictive architectures, which assumes that minimizers are unique up to rotation. [Li (arXiv:2611.16182)](https://arxiv.org/abs/2611.16182) argues that, for same-state pairs under a hard-whitening population objective, this premise is unsatisfiable when the feature dimension is below $d_z - 1$, where $d_z$ is the number of world states. [Xu (arXiv:2611.12137)](https://arxiv.org/abs/2611.12137) gives counterexamples to it for soft Gaussian regularization. The theorems here do not use that premise. They assume exact task solutions, spanning tasks and exact whitening instead, and they do not settle the dispute.

### Contrastive optimum and realizability

For positive weights $p, q$ the pairwise binary NCE risk

```math
\ell(s) = p \log(1 + e^{-s}) + q \log(1 + e^{s})
```

is minimal at the log-odds score $s = \log(p / q)$ (`ncePairLoss_min`), and no other score attains the minimum (`ncePairLoss_eq_min_iff`). For $p = 0 < q$ there is no minimum, because every score can still be improved (`ncePairLoss_zero_no_minimizer`). Optimality is therefore required only at pairs with positive co-occurrence, and distributions with zeros are covered.

With $k > 0$ negatives per positive, an encoder that is optimal at these pairs has the kernel $\log \frac{P(z, z')}{k P(z) P(z')}$ at every pair with $P(z, z')$, $P(z)$ and $P(z')$ positive (`pairOptimal_kernel_eq_pmi`).

An encoder of a modality sees only the observation $x = \psi(z)$ and not the world state $z$. Its weights are the observable laws

```math
P_\psi(x, x') = \sum_{\psi(z) = x} \sum_{\psi(z') = x'} P(z, z'), \qquad P_\psi(x) = \sum_{\psi(z) = x} P(z) ,
```

called `pushPos` and `pushMarg` for a finite world. An encoder that is optimal for these weights (`ModalOptimal`) has the PMI kernel of the observable law, also if $\psi$ is not injective (`modalOptimal_kernel_eq_modal_pmi`). An example with two correlated world states and one common observation shows the difference: an encoder that is optimal for the observable law exists, but no encoder is optimal at every pair of world states (`modalOptimal_of_noninjective_view`).

If $\psi$ is a bijection, the observable laws are the world laws (`pushPos_equiv`, `pushMarg_equiv`). Hence two modalities that each see the world through a bijection agree with the world PMI kernel—and therefore with each other—at every world-state pair $(z, z')$ with positive co-occurrence $P(z, z') > 0$ and positive marginals $P(z), P(z') > 0$ (`cross_modal_pmi_convergence`). On excluded pairs with positive marginals but zero co-occurrence the pairwise NCE risk has no minimizer (`ncePairLoss_zero_no_minimizer`), and the two kernels may differ.

A pointwise optimal encoder need not exist. If $0 < P(z, z) < k P(z)^2$ for some state $z$ with $P(z) > 0$, no encoder of any finite dimension is optimal, because an inner-product kernel is nonnegative on the diagonal (`pairOptimal_unrealizable`). This concerns the kernel without an additive offset. Huh et al. allow a constant offset and give a smoothness condition under which the shifted kernel is positive semidefinite (Proposition F.1 of arXiv:2405.07987v5), so the result marks where that offset is needed and does not contradict them.

If a modality carries an independent nuisance variable, the optimal score is the sum of the world term and a nuisance term (`pmiScore_product`). At a pair with positive factors, an optimal encoder has the world kernel if and only if the nuisance factorizes at that pair (`bad_view_kernel_eq_world_iff`).

### Adapter transfer and anchor starvation

With equal kernels and $d$ spanning anchors, a linear adapter that fits the anchors exactly is orthogonal and exact on every input (`AdapterTransfer.anchor_adapter_isOrthogonal`, `zero_shot_transfer`). Affine heads of one model can then be pulled back to the other (`skill_transplant`).

The approximate version allows different feature dimensions $d$ and $e$. It assumes some matrix $Q \in \mathbb{R}^{e \times d}$, orthogonal or not, with $\lVert g(u) - Q f(u) \rVert \le \varepsilon$ for all $u$, and an adapter $W \in \mathbb{R}^{e \times d}$ with anchor residuals at most $\delta$. For an input with the expansion $f(x) = \sum_i c_i f(a_i)$, `quantitative_transfer` proves

```math
\lVert W f(x) - g(x) \rVert \le \varepsilon + (\delta + \varepsilon) \sum_i |c_i| .
```

A downstream function with Lipschitz constant $L$ multiplies the bound by $L$ (`quantitative_skill_transfer`). Given a singular value decomposition $U \Sigma V^\top$ of the cross-covariance, $U V^\top$ minimizes the squared stitching loss among orthogonal adapters (`procrustes_optimal`).

Spanning anchors are necessary. Take $g = f$ and a unit vector $e$ orthogonal to all anchor features. The Householder reflection $H = I - 2 e e^\top$ is orthogonal and fits every anchor exactly. For every input with $f(x) = c\,e$ and real $c \ne 0$, its error is positive and equals $2 \lVert f(x) \rVert$ (`anchor_rank_deficiency_ood_catastrophe`). A two-point instance refutes transfer from equal kernels and a perfect orthogonal anchor fit alone (`transfer_without_spanning_anchors_nogo`).

### Weight-space gauge symmetries and merging

Permuting hidden neurons, for any activation, and orthogonal changes of the hidden frame leave both the function and the hidden kernel unchanged (`ThetaWeightSpace.mlpEval_perm_invariant`, `mlpHidden_kernel_perm_invariant`, `netEval_gauge_invariant`, `repKernel_gauge_invariant`). Averaging raw weights does not respect these symmetries:

- Every linear head on a backbone with some nonzero output has a gauge copy with the same function and kernel, such that the midpoint of the two heads outputs zero on any backbone (`naive_weight_merge_collapse_nogo`).
- A concrete ReLU network with two hidden neurons and its neuron-swapped copy compute the same function, but the network with averaged weights is identically zero (`relu_neuron_swap_merge_nogo`).

Transport into a common frame (`theta`) removes the ambiguity. If $h_2 = Q h_1$, $h_1$ has $d$ spanning anchors and both networks compute the same function, the transported head satisfies $W_2 Q = W_1$ (`theta_canonical_head_unique`). Spanning features are necessary (`canonical_head_needs_spanning_nogo`). Under $h_2 = Q h_1$ alone, the merged head $(1 - t) W_1 + t W_2 Q$ on the single backbone $h_1$ equals the weighted output ensemble of both experts (`hive_single_backbone_merge`). Both theorems hold for every aligning matrix $Q$, also between different hidden dimensions. An orthogonal gauge is a special case.

### Gated blocks and several adapters on one base

A gated block computes $x \mapsto W_\downarrow (\phi(W_g x) \odot W_\uparrow x)$, which is `SwiGLU` for $\phi = \mathrm{SiLU}$. Its function does not change if the hidden neurons are permuted, the rows of $W_\uparrow$ are multiplied by nonzero factors $c_i$ and the columns of $W_\downarrow$ by $c_i^{-1}$, for every activation $\phi$ (`swigluEval_perm_diag_invariant`). The scalings $c$ and $-c$ give two copies whose weight midpoint outputs zero, although both share the gate matrix (`swiglu_opposite_gauge_midpoint_zero`). A block with two hidden neurons and the scalings $(1, -1)$ and $(-1, 1)$ is a concrete instance with a nonzero function (`swiglu_diag_gauge_midpoint_collapse_nogo`).

Adapters on one frozen block have nothing to align. Let adapter $r$ add $U_r$ to $W_\uparrow$ and $D_r$ to $W_\downarrow$, keep the gate, and let the weights $w_r$ sum to $1$. With the gate values $g = \phi(W_g x)$, the block with the summed adapters $\bar U = \sum_r w_r U_r$ and $\bar D = \sum_r w_r D_r$ equals the weighted ensemble of the adapted blocks plus the remainder

```math
\bar D \, (g \odot \bar U x) - \sum_r w_r D_r (g \odot U_r x)
```

(`swiglu_shared_base_multi_adapter_decomp`). For $w_r \ge 0$, gate values $|g_i| \le G$ and Frobenius norms $\lVert U_r \rVert \le a$, $\lVert D_r \rVert \le b$, the remainder has norm at most $2 G a b \lVert x \rVert$, which is of second order in the size of the adapters (`swiglu_multi_adapter_remainder_le`). Adapters that also change the gate are not covered.

### Neighborhood order versus metric scale

If one distance function is a strictly monotone function of another, all comparisons, rank counts and ordinal neighborhoods agree (`ViewTopology.isCloserThan_warp_iff`, `rankCount_warp`, `knnSet_warp`). The mutual-kNN overlap is then $1$ whenever the neighborhood has exactly $k > 0$ points, that is, without a tie at the border (`mutualKnn_warp_eq_one`).

The converse direction fails for metric agreement. The point sets $\lbrace 0, 1, 3 \rbrace$ and $\lbrace 0, 1, 4 \rbrace$ on a line agree on every comparison of pairwise distances, but no positive factor matches the squared distances, no similarity maps one set to the other, and linear CKA is strictly between $0$ and $1$ (`ordinal_alignment_without_isometry`, `line_cka_lt_one`). The simpler pair $\lbrace 0, 1, 2 \rbrace$ and $\lbrace 0, 1, 3 \rbrace$ does not work, because a tie in the first set is broken in the second (`tie_breaks_ordinal_agreement`).

The gap can be as large as possible. Let $f(i) = i + i^2 / (2 n^2)$ for $i = 0, \dots, n - 1$. Distances from a common point have no ties (`scheduleRep_no_ties`), so every ordinal neighborhood with $k \le n - 1$ has exactly $k$ points (`scheduleRep_knnSet_card`). For $\varepsilon > 0$ let $g_\varepsilon(i) = (e_i, \varepsilon f(i))$ in dimension $n + 1$. The squared distances of $g_\varepsilon$ are a strictly monotone warp of those of $f$ (`repDistSq_onehot_eq_warp`, `distWarp_strictMono`), hence the mutual-kNN overlap is $1$ at every point and for all $1 \le k \le n - 1$ (`schedule_mutualKnn_eq_one`). For $n \ge 2$ and $S = \sum_i (f(i) - \bar f)^2 > 0$ linear CKA has the closed form (`cka_onehot_eq`)

```math
\mathrm{CKA}(f, g_\varepsilon) = \frac{1 + \varepsilon^2 S}{\sqrt{(n - 1) + 2 \varepsilon^2 S + \varepsilon^4 S^2}} .
```

For $\varepsilon^2 S \le 1$ it is at most $2 / \sqrt{n - 1}$ (`cka_onehot_le`, `mutualKnn_one_cka_le`). For every $\eta > 0$ and all large $n$ there are thus two representations with identical neighborhoods and CKA strictly between $0$ and $\eta$ (`mutualKnn_one_cka_collapse`). The dimension of $g_\varepsilon$ grows with $n$.

[Gröger, Wen and Brbić (arXiv:2602.14486)](https://arxiv.org/abs/2602.14486) report that, after calibration, global spectral similarity across modalities largely disappears while local neighborhood similarity remains. The examples show that these two kinds of measure can disagree. They do not reproduce their calibration or their data.

### Spectral translation gain, residual repair pitfalls, and superposition nullspaces

For a canonical correlation $\rho > 0$, threshold $\tau \ge 0$ and power $p \in \mathbb{N}$, the filtered mode gain $\max(1 - \tau / \rho, 0)\,\rho^p$ vanishes for $\rho \le \tau$ (`ProtocolAndSuperposition.modeGain_hard_threshold_zero`), equals $\max(\rho - \tau, 0)$ at $p = 1$ (`modeGain_soft_threshold`), and interpolates at $\tau = 0$ between unit gain ($p = 0$, whitened Procrustes) and linear gain $\rho$ ($p = 1$, SVD-ridge) (`modeGain_whitened_vs_ridge_duality`).

In residual-block repair, the full-state error $(u + \hat\Delta) - (u + \Delta)$ equals the jump error $\hat\Delta - \Delta$ (`skip_stream_error_eq`), yet an inverted jump $\hat\Delta = -\Delta$ has jump $R^2 = -3$ (`inverted_jump_r2`) while achieving relative full-state squared error at most $\varepsilon$ whenever an orthogonal skip stream $u$ satisfies $(4/\varepsilon - 1)\lVert \Delta \rVert^2 \le \lVert u \rVert^2$ (`skip_stream_mse_illusion`, with concrete witness at $\varepsilon = 1/100$ in `skip_stream_illusion_witness`). Moreover, a factorized transplant $W_{\mathrm{down}} T$ initialized at $(0, 0)$ outputs zero and has zero directional derivatives along every perturbation of either factor (`joint_factor_zero_stationary_trap`, `joint_factor_loss_stationary`). Finally, any overcomplete dictionary $D \in \mathbb{R}^{d \times M}$ with $d < M$ admits a nonzero feature combination $v \in \mathbb{R}^M$ sent to zero simultaneously by every linear stitching map $T \in \mathbb{R}^{e \times d}$ across all target dimensions $e$ (`superposition_linear_stitching_nullspace`).

## Verification

Run from the collection root with the pinned Lean toolchain and Python 3.11 or later.

```bash
lake exe cache get
lake build PlatonicRep
bash scripts/verify_all.sh entries/platonic-representations
python3 entries/platonic-representations/verify/test_platonic_rep.py
python3 entries/platonic-representations/benchmarks/check_saved_results.py
```

The last command needs only the Python standard library. It compares the saved results with the tables of the empirical report. How to repeat the measurements on the pretrained models is described in [`benchmarks/README.md`](benchmarks/README.md).

## Open Directions

- **Training dynamics:** The theorems start from exact optima or exact task solutions. Conditions under which stochastic gradient descent on a non-convex loss reaches such points are open here.
- **Partial observability:** `cross_modal_pmi_convergence` assumes bijective observation maps. `modalOptimal_kernel_eq_modal_pmi` covers one modality that merges world states. Compare the kernels of two modalities that merge different states, or that observe the world with noise.
- **Finite samples:** Replace exact kernels, exact whitening and population-level optimality by empirical versions with concentration rates, and propagate them through `quantitative_transfer`.
- **Fixed dimension:** `mutualKnn_one_cka_collapse` uses a target dimension that grows with the number of points. Decide how small CKA can become under complete neighborhood agreement in a fixed dimension.
- **Adapters on the gate:** Bound the merging error if the adapters also change the gate matrix, under a Lipschitz condition on the activation.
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
