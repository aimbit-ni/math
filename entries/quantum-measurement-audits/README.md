# Formal Audit & Mathematical Extensions of Three Quantum/Physics Preprints in Lean 4 (`SageAudit`)

Machine-checked mathematical audit, certified counterexamples, and repaired theorems for three preprints ([Zenodo 20749928](https://zenodo.org/records/20749928), [20751891](https://zenodo.org/records/20751891), and [20752067](https://zenodo.org/records/20752067)), formalized in **Lean 4 (`v4.33.1`) / Mathlib** (**410 verified proofs**: `406` public theorems/lemmas + `4` private helper theorems, `0 sorry`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, no `native_decide` or `bv_decide`).

> **Scope note:** Every theorem and counterexample applies strictly to the stated mathematical models (matrices, operators, states, and ODE trajectories). Lean certifies mathematical validity of the formalized statements, not physical or experimental truth of the underlying hypotheses. [`Axioms.lean`](Axioms.lean) prints axiom footprints for all `406` public theorems/lemmas plus `2` generated `IsOrthProj` projections (`408` commands); [`scripts/verify_all.sh`](../../scripts/verify_all.sh) additionally audits all `TheoremVal` and `DefinitionVal` constants (including all `410` proofs and `4` private helpers) directly in the compiled kernel `Environment`.

---

## Preprint & Module Map

| Preprint | Principal Audited & Extended Results | Modules in `SageAudit/` |
|---|---|---|
| **[20749928](https://zenodo.org/records/20749928)** · Relational Structure of Observation | Two normalized counterexamples separating energy-level count from Schmidt rank; mixed-state singlet exclusion (`8×8` PSD); 4-qubit parallel-singlet signed-coherence witness balance & $X^{\otimes 4}$ parity closure; exact CHSH mirror tilt window ($S > 2 \iff t < V$ for $t > 0$) | [`Energy.lean`](SageAudit/Energy.lean), [`Exclusion.lean`](SageAudit/Exclusion.lean), [`Feasibility.lean`](SageAudit/Feasibility.lean), [`Twins.lean`](SageAudit/Twins.lean), [`Closure.lean`](SageAudit/Closure.lean), [`Fringes.lean`](SageAudit/Fringes.lean), [`Breakthroughs.lean`](SageAudit/Breakthroughs.lean), [`RelationalW.lean`](SageAudit/RelationalW.lean), [`blueprint_tidal.lean`](blueprint_tidal.lean), [`defs_audit.lean`](defs_audit.lean) |
| **[20751891](https://zenodo.org/records/20751891)** · Global Reversibility & Local Arrow of Time | Refutation and diagonal two-mode `↔` characterization of Eq. (4), trace-preserving two-branch repair of Eq. (5), and projected-branch bound for Corollary 1; pure qubit collision (`Q = diag(1,0), U = I_2`) and conditional arbitrary-dimension reflection `coherent_obstruction`; append-only real reduced register rank step $r' = r + 1 \iff p > 0$; schedule fluctuation identity $(1 - \bar p)^2 - P_2 = (p_0 - p_1)^2 / 4$ | [`GlobalReversibility.lean`](SageAudit/GlobalReversibility.lean), [`Records.lean`](SageAudit/Records.lean), [`Reflection.lean`](SageAudit/Reflection.lean), [`Survival.lean`](SageAudit/Survival.lean) |
| **[20752067](https://zenodo.org/records/20752067)** · Finite Membrane Dynamics | Sharp cubic fold threshold $R^2(R_{\ast} - R) \le \frac{4}{27} R_{\ast}^3$ for $R > 0, R_{\ast} \ge 0$ (equality $\iff R = \frac{2}{3} R_{\ast}$); uniform force margin $F_{\min} > 0$; **finite-time cutoff theorem** ($\exists t > 0, R(t) = R_{\min}$) for uniformly upper-bounded damped trajectories above the fold with arbitrary initial velocity sign $v(0)$; Kerr Unruh/Hawking cubic spin bracket | [`MembraneGeometry.lean`](SageAudit/MembraneGeometry.lean), [`Collapse.lean`](SageAudit/Collapse.lean) |

---

## 1. Occupied Energy Levels vs. Schmidt Rank (20749928, §10.3d)

Let $C_{ij} \in \mathbb{C}$ (`i, j : Fin d`) be pure-state amplitudes in a fixed equal-dimension tensor product basis with real energy labels $E_{ij} \in \mathbb{R}$ and $H = \mathrm{diag}(E)$. Defining Schmidt rank as $\mathrm{rank}_{\mathbb{C}}(C)$ (`Matrix.rank`) and counting distinct occupied energy labels $\mathrm{card}\bigl(E(\mathrm{supp}(C))\bigr)$, [`SageAudit.Energy.aligned_count`](SageAudit/Energy.lean) proves for every finite dimension $d$:

```math
\bigl(\forall i \ne j,\ C_{ij} = 0\bigr) \land \mathrm{InjOn}(E, \mathrm{supp}(C))
\implies
\mathrm{card}\bigl(E(\mathrm{supp}(C))\bigr) = \mathrm{rank}_{\mathbb{C}}(C).
```

Two normalized two-qubit counterexamples show that energy injectivity on the occupied support cannot be omitted from the diagonal theorem, and that equality of the two counts does not imply diagonality in the chosen basis (so the implication cannot be reversed):

| Normalized state (basis $00, 01, 10, 11$) | Diagonal of $H$ | Distinct energies | Schmidt rank | Theorem & Logical Role |
|---|---|---:|---:|---|
| $(\lvert 00\rangle + \lvert 11\rangle)/\sqrt{2}$ | $(0, 1, 2, 0)$ | $1$ | $2$ | `degenerate_bell`: diagonality alone is insufficient without energy injectivity on $\mathrm{supp}(C)$ |
| $(\lvert 01\rangle + \lvert 10\rangle)/\sqrt{2}$ | $(0, 1, 2, 3)$ | $2$ | $2$ | `rotated_counterexample`: matching counts do not imply diagonality in the fixed computational basis |

---

## 2. Singlet Monogamy Exclusion & Four-Qubit Parallel-Singlet Closure (20749928, §12.2)

- **Arithmetic incompatibilities in the printed §12.2 table (`Breakthroughs.lean`):** Substituting the printed visibility numbers for focal qubit `0` into the stated CKW-style and Toner–Verstraete expressions yields $1^2 - (0.990^2 + 1^2 + 1^2) = -1.9801$ (`sec12_2_page55_ckw_negative`) and $(2\sqrt{2})^2 + (2\sqrt{2})^2 = 16 > 8$ (`sec12_2_page55_toner_verstraete_violated`). *(These theorems certify the arithmetic incompatibilities of the substituted numerical values; general convex-roof tangle and the general Toner–Verstraete theorem are not separately formalized.)*
- **Mixed-state exclusion on `8×8` density matrices (`Exclusion.lean` & `Feasibility.lean`):** Grouping three qubits as $((0, 2), 1)$ with singlet projector $P = \lvert\psi^-\rangle\langle\psi^-\rvert_{02} \otimes I_1$, [`singlet_support`](SageAudit/Exclusion.lean) proves $P \rho P = \rho$ for every `8×8` complex matrix satisfying Mathlib `ρ.PosSemidef`, `ρ.trace = 1` (that is, $\mathrm{Tr}(\rho) = 1$), and $\mathrm{Tr}(P\rho) = 1$. For a state with `ρ.PosSemidef`, `ρ.trace = 1` and $\mathrm{Tr}(P\rho) = 1$, and for any $S, M \in \mathbb{C}^{2\times 2}$ with $\mathrm{Tr}(S) = 0$ ($M$ not even required to be Hermitian), [`mixed_exclusion`](SageAudit/Exclusion.lean) proves zero correlation between a traceless observable on qubit `0` and qubit `1`:

```math
\mathrm{Tr}\bigl[((S \otimes I_2) \otimes M)\rho\bigr] = 0 \qquad (\mathrm{Tr}(S) = 0),
```

  with non-vacuity certified on the mixed density matrix $\rho = P / 2$ in [`feasible_mixed`](SageAudit/Feasibility.lean).
- **Constructive 4-qubit parallel-singlet model (`Twins.lean` & `Closure.lean`):** Pairing singlets across $(0, 2)$ and $(1, 3)$ with real parameters $g : \mathrm{Fin}(4) \to \mathbb{R}$ and attenuation factors $\lambda_i = e^{-2 g_i}$ yields computational-basis partial traces $\rho_{01} = \rho_{03} = I_4/4$, $\rho_{02} = D(\lambda_0 \lambda_2)$, $\rho_{13} = D(\lambda_1 \lambda_3)$ (`four_marginals`, where $D(v)$ vanishes outside $\lbrace 01, 10 \rbrace$ and has diagonal entries $1/2$ and off-diagonal entries $-v/2$ on $\lbrace 01, 10 \rbrace$). For the visibility functional $V_{ij} = -\mathrm{Re}\langle X_i X_j\rangle$ and the signed coherence functional $B_0 = \mathrm{cut}(\rho)$ across $0 \mid 123$, `parallel_budget` proves $V_{01} = V_{03} = 0$ and the exact witness balance $B_0^2 - (V_{01}^2 + V_{02}^2 + V_{03}^2) = 0$; combining `parallel_budget` ($V_{03} = 0$) with `measured_closure` yields the four-spin parity closure for all $g : \mathrm{Fin}(4) \to \mathbb{R}$:

```math
\langle X^{\otimes 4} \rangle = V_{02} V_{13} = \exp\bigl[-2(g_0 + g_1 + g_2 + g_3)\bigr], \qquad V_{03} V_{12} = 0 < V_{02} V_{13}.
```

  *(The algebraic matrix identities hold for all $g_i \in \mathbb{R}$; physical local dephasing corresponds to $g_i \ge 0$, while PSD of the full damped `16×16` matrix and identification of $B_0^2$ with convex-roof tangle are outside the scope of these modules.)*

---

## 3. Anisotropic CHSH Mirror Tilt Window & Orthogonal Null Bound (20749928, §§7.1, 9.5)

For anisotropic correlations $E_V(a, b) = -(c_A c_B + V s_A s_B)$ with Alice on $(1, 0), (0, 1)$ and Bob on unit mirror axes $(c, \pm s)$ ($c^2 + s^2 = 1$), the CHSH combination is $S = 2(c + V s)$. In [`SageAudit/Fringes.lean`](SageAudit/Fringes.lean):
- `mirror_loss` and `optimal_pair`: $4(1 + V^2) - S^2 = 4(s - V c)^2$, attaining $S_{\max} = 2\sqrt{1 + V^2}$ within the mirror family at $(c, s) = (1, V)/\sqrt{1 + V^2}$.
- Parameterizing Bob's unit axis rationally by $t \in \mathbb{R}$ via $(c, s) = \bigl(\frac{1 - t^2}{1 + t^2}, \frac{2t}{1 + t^2}\bigr)$, `tilt_score` proves $S = 2 + \frac{4 t (V - t)}{1 + t^2}$ for all real $V, t$, and for **$t > 0$**, `tilt_window` establishes:

```math
t > 0 \implies \bigl(S > 2 \iff t < V\bigr).
```

  Hence **every** $V > 0$ admits a classical-bound violation (e.g. at $t = V/2 > 0$). By contrast, fixing $c = s = 1/\sqrt{2}$ ($45^\circ$) inside the mirror family gives $S_{45^\circ} = \sqrt{2}(1 + V)$ (requiring $V > \sqrt{2} - 1$), while the separately formalized transverse-attenuation threshold (`chsh_transverse_threshold_iff` in `RelationalW.lean`) satisfies $2\sqrt{2} e^{-4g} = 2 \iff g = (\ln 2)/8$.
- **Orthogonal-detector null bound (`Breakthroughs.lean` & `blueprint_tidal.lean`):** For orthogonal **unit** detector axes ($c_A^2 + s_A^2 = 1$, $c_B^2 + s_B^2 = 1$, $c_A c_B + s_A s_B = 0$) and physical visibility **$0 \le V \le 1$**, `orthogonal_null_experiment_theorem` proves $E_1 = 0$, $E_V = -(1 - V)c_A c_B$, and $|E_V| \le (1 - V)/2$ (with the pure geometric bound $4(c_A c_B)^2 \le 1$ isolated in [`null_signal_quarter_bound`](blueprint_tidal.lean)), refuting the naive claim that decoherence always decreases $|E|$ (`naive_decoherence_weakens_abs_corr_refuted`, witness $-12/25$ at $V = 0$ vs. $0$ at $V = 1$).

---

## 4. Reversible Evolution, Kraus Record Collisions & Schedule Cost (20751891, §§4–8)

- **Refutations & repairs (`GlobalReversibility.lean`):** In the diagonal two-mode model ($Q = Q' = \mathrm{diag}(1, 0), U = I$), Eq. (4) fails verbatim at $(a, b) = (4/5, 3/5)$ (`eq4_verbatim_refuted`) and, assuming $b \ne 0$, holds **if and only if** $a = 0$ (`eq4_holds_iff_zero_present`). Single-branch Eq. (5) is not trace-preserving (`eq5_verbatim_not_trace_preserving`) and is repaired by two-branch Kraus completeness and trace preservation over $\mathbb{R}$ (`eq5_repaired_kraus_completeness`, `eq5_repaired_trace_preserving`). Corollary 1 fails along full unitary evolution at $(1, 0)$ (`corollary1_full_evolution_refuted`) and holds as the one-way projected-branch norm inequality $\lVert Q' U \psi_+ \rVert^2 \le \lVert \psi_+ \rVert^2$ for real orthogonal projectors $Q'$ and orthogonal $U$ (`corollary1_repaired_future_branch`).
- **Irrecoverable phase collisions even when both outcomes are recorded (`Records.lean` & `Reflection.lean`):** Define the Kraus-form two-branch flagged channel $\mathcal{F}(\rho) = \mathrm{diag}(B_Q(\rho), B_{I-Q}(\rho))$ with $B_Q(\rho) = (Q U)\rho(Q U)^\dagger$ (`Records.complete` and `flagged_trace` verify Kraus completeness and trace preservation when $Q^\dagger = Q = Q^2$ and $U^\dagger U = I$; ancillary complete-positivity extensions are not separately formalized). Specializing to **$Q = \mathrm{diag}(1, 0)$ and $U = I_2$**, the distinct pure qubit density matrices

```math
\rho_+ = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}, \qquad
\rho_- = \frac{1}{2}\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}
```

  produce identical selected-branch and flagged outputs (`collision`), ruling out **any** recovery map on the density-state domain without linearity or continuity assumptions (`no_physical_recovery`). In arbitrary finite dimension, assuming $Q^\dagger = Q = Q^2$, two-sided unitarity $U^\dagger U = U U^\dagger = I$, a density matrix $\rho$ ($\rho \succeq 0, \mathrm{Tr}(\rho) = 1$), and nonzero inter-branch coherence $(Q U)\rho((I-Q)U)^\dagger \ne 0$, `coherent_obstruction` proves that the reflection $J = U^\dagger(2Q - I)U$ yields a distinct density state $J \rho J^\dagger \ne \rho$ with identical outputs under both $B_Q$ and $\mathcal{F}$.
- **Append-only register rank & inhomogeneous schedule loss (`Records.lean` & `Survival.lean`):** In the block-diagonal append-only memory model where reduced register state takes the real part of the partial trace over system indices, appending a fresh orthogonal slot changes real matrix rank from $r$ to $r'$ with $r \le r'$, $r' = r + 1 \iff p > 0$, and $r' = r \iff p = 0$ where $p = \mathrm{Re}(\mathrm{Tr}(B_Q(\rho)))$ (`reduced_record_rank`). For survival product $P_n = \prod_{i=0}^{n-1}(1 - p_i)$ with **$n \ge 1$**, $0 \le p_i \le 1$, and mean $\bar p = \frac{1}{n}\sum p_i$, `schedule_bound` proves $P_n \le (1 - \bar p)^n$, while for $n = 2$ and arbitrary $p_0, p_1 \in \mathbb{R}$, `fluctuation_cost` gives the exact algebraic identity:

```math
(1 - \bar p)^2 - P_2 = \frac{(p_0 - p_1)^2}{4}.
```

---

## 5. From the $4/27$ Cubic Fold Threshold to Finite-Time Cutoff (20752067, §§20, 23)

- **Sharp static threshold (`MembraneGeometry.lean`):** For **$R > 0$ and $R_{\ast} \ge 0$**, `cosmo_fold_cubic_bound` and `cosmo_fold_cubic_eq_iff` prove:

```math
R^2 (R_{\ast} - R) \le \frac{4}{27} R_{\ast}^3, \qquad \text{equality} \iff R = \frac{2}{3} R_{\ast}.
```

  Consequently, for $V'(R) = K(R - R_{\ast}) + A / R^2$ with $R > 0$, $R_{\ast} \ge 0$, $K > 0$, and $A / K > \frac{4}{27} R_{\ast}^3$, the restoring force is strictly positive (`cosmo_no_equilibrium_above_fold`).
- **Dynamic finite-time cutoff (`Collapse.lean`):** Under the above-fold parameter conditions ($M > 0$, $\Gamma \ge 0$, $K > 0$, $R_{\ast} \ge 0$, $A/K > \frac{4}{27} R_{\ast}^3$, $0 < R_{\min} \le R_{\max}$), `fold_margin` gives $V'(R) \ge F_{\min} = \bigl(A - \frac{4}{27} K R_{\ast}^3\bigr) / R_{\max}^2 > 0$ on $[R_{\min}, R_{\max}]$. Assume $R : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, \infty)$ with $R(0) > R_{\min}$, and that **whenever $t \ge 0$ and $R(t) > R_{\min}$**, all four conditions hold simultaneously:

```math
R(t) \le R_{\max}, \qquad R'(t) = v(t), \qquad v'(t) = a(t), \qquad M a(t) + \Gamma v(t) + V'(R(t)) = 0
```

  (where derivatives are pointwise Mathlib `HasDerivAt`). Then [`finite_cutoff`](SageAudit/Collapse.lean) proves — via $P = M v + \Gamma R$, two Mean Value Theorem steps, and continuity, with **no sign restriction on $v(0)$** — that the trajectory hits the cutoff in finite positive time:

```math
\exists t > 0,\quad R(t) = R_{\min}.
```

  *(Note: the uniform upper bound $R(t) \le R_{\max}$ while $R(t) > R_{\min}$ is an explicit hypothesis of `finite_cutoff`; ODE solution existence and derivation of $R_{\max}$ from initial energy are separate questions.)*

---

## Verification

From the repository root:

```bash
lake exe cache get
lake build SageAudit
lake env lean -DElab.async=false -E hasSorry entries/quantum-measurement-audits/Axioms.lean
```

## Open Directions

- **Full `16×16` positive-semidefiniteness & convex-roof tangle comparison (`Twins.lean`, `Closure.lean`):** Characterize the exact real attenuation parameter domain $(g_0, g_1, g_2, g_3)$ on which the damped `16×16` parallel-singlet matrix is positive semidefinite, and relate the signed-coherence functional $B_0^2$ to convex-roof 4-qubit tangle.
- **Energy-derived upper trajectory bound & ODE existence (`Collapse.lean`):** Derive the uniform upper hypothesis $R(t) \le R_{\max}$ (while $R(t) > R_{\min}$) from non-increasing mechanical energy $\frac{1}{2} M v^2 + V(R)$ under $\Gamma \ge 0$, and couple `finite_cutoff` with local-to-cutoff Picard–Lindelöf existence on $(R_{\min}, \infty)$.

## Citation

```bibtex
@misc{ioannidis2026quantumpreprintaudits,
  author       = {Ioannidis, Nikolaos},
  title        = {Formal Audit, Counterexamples, and Mathematical Extensions of Three Quantum and Physics Preprints in {Lean 4}},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/quantum-measurement-audits}}
}
```
