-- SPDX-License-Identifier: MIT
import SageAudit.Breakthroughs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace SageAudit.Energy
open Matrix
abbrev PairIndex (d : ℕ) := Fin d × Fin d
variable {d : ℕ}

def hamiltonian (E : PairIndex d → ℝ) : Matrix (PairIndex d) (PairIndex d) ℂ :=
  diagonal (fun p => (E p : ℂ))
def coeff (C : PairIndex d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of (fun i j => C (i,j))
def schmidtRank (C : PairIndex d → ℂ) := (coeff C).rank
def modes (C : PairIndex d → ℂ) := Finset.univ.filter (fun p => C p ≠ 0)
def levels (E : PairIndex d → ℝ) (C : PairIndex d → ℂ) := (modes C).image E
def aligned (C : PairIndex d → ℂ) := ∀ i j, i ≠ j → C (i,j) = 0

def s : ℂ := ↑(Real.sqrt (1/2))
def bell (p : PairIndex 2) : ℂ := if p.1 = p.2 then s else 0
def deg (p : PairIndex 2) : ℝ := !![0,1;2,0] p.1 p.2
def splitE (p : PairIndex 2) : ℝ := !![0,1;2,3] p.1 p.2
def cross (p : PairIndex 2) : ℂ := if p.1 = p.2 then 0 else s
def had : Matrix (Fin 2) (Fin 2) ℂ := !![s,s;s,-s]
def phiMinus : Matrix (Fin 2) (Fin 2) ℂ := !![s,0;0,-s]

attribute [local simp] Fin.sum_univ_two Fintype.sum_prod_type Fin.forall_fin_two Prod.forall
attribute [local simp] Matrix.mul_apply Matrix.one_apply Matrix.diagonal_apply
lemma mode_inj (C : PairIndex d → ℂ) (E : PairIndex d → ℝ)
    (h : Set.InjOn E {p | C p ≠ 0}) : Set.InjOn E ↑(modes C) := by simp_all [SageAudit.Energy.modes]
lemma diagonal_entry (C : PairIndex d → ℂ) (h : aligned C) (i j : Fin d) :
    C (i,j) = if i = j then C (i,i) else 0 := by
      have h_1 := by unfold SageAudit.Energy.aligned at h; exact h
      grind (splits := 4) (ematch := 3)
lemma diagonal_coeff (C : PairIndex d → ℂ) (h : aligned C) :
    coeff C = diagonal (fun i => C (i,i)) :=
  Matrix.ext (fun i j => (diagonal_entry C h i j).trans (Matrix.diagonal_apply (fun k => C (k,k)) i j).symm)
lemma mode_norm_entry (C : PairIndex d → ℂ) (i j : Fin d)
    (he : C (i,j) = if i=j then C (i,i) else 0) :
    C (i,j) ≠ 0 ↔ (if i=j then ‖C (i,i)‖ else 0) ≠ 0 := by
      constructor
      · intro h
        intro h1
        simp_all
      · intro h
        intro h1
        simp_all

lemma norm_modes (C : PairIndex d → ℂ) (h : aligned C) :
    modes C = Finset.univ.filter (fun p : PairIndex d =>
      (if p.1 = p.2 then ‖C (p.1,p.1)‖ else 0) ≠ 0) :=
  Finset.filter_congr (fun p _ => mode_norm_entry C p.1 p.2 (diagonal_entry C h p.1 p.2))
lemma norm_filter (C : PairIndex d → ℂ) :
    Finset.univ.filter (fun i => ‖C (i,i)‖ ≠ 0) =
    Finset.univ.filter (fun i => C (i,i) ≠ 0) := by norm_num
lemma rank_filter (w : Fin d → ℂ) : (diagonal w).rank =
    (Finset.univ.filter (fun i => w i ≠ 0)).card :=
  (Matrix.rank_diagonal w).trans (Fintype.card_subtype _)
lemma root_value : (Real.sqrt (1/2))^2 = 1/2 := by norm_num
lemma cast_half : ((↑(1/2 : ℝ)) : ℂ) = 1/2 := by norm_num

lemma s_sq : s^2 = 1/2 :=
  (Complex.ofReal_pow _ _).symm.trans ((congrArg Complex.ofReal root_value).trans cast_half)
lemma s_nonzero : s ≠ 0 := by
  intro h
  simp_all [SageAudit.Energy.s]
lemma s_star : star s = s := by simp_all [SageAudit.Energy.s]
lemma s_norm : ‖s‖^2 = 1/2 := by simp (disch := positivity) [SageAudit.Energy.s]
attribute [local simp] s_star s_norm s_nonzero s_sq bell cross coeff had phiMinus deg splitE
lemma bell_norm : (∑ p, ‖bell p‖^2) = 1 := by norm_num
lemma cross_norm : (∑ p, ‖cross p‖^2) = 1 := by norm_num
lemma pair_univ : (Finset.univ : Finset (PairIndex 2)) = {(0,0),(0,1),(1,0),(1,1)} := by rfl
attribute [local simp] modes pair_univ Matrix.det_fin_two

lemma bell_iff (p : PairIndex 2) : bell p ≠ 0 ↔ p.1 = p.2 := by
  constructor
  · intro h
    simp_all [SageAudit.Energy.bell]
  · intro h
    intro h1
    simp_all [SageAudit.Energy.bell]
lemma diag_cases :
    ((0:Fin 2) = 0 ↔ (0,0) ∈ ({(0,0),(1,1)} : Finset (PairIndex 2))) ∧
    ((0:Fin 2) = 1 ↔ (0,1) ∈ ({(0,0),(1,1)} : Finset (PairIndex 2))) ∧
    ((1:Fin 2) = 0 ↔ (1,0) ∈ ({(0,0),(1,1)} : Finset (PairIndex 2))) ∧
    ((1:Fin 2) = 1 ↔ (1,1) ∈ ({(0,0),(1,1)} : Finset (PairIndex 2))) := by
      refine ⟨?_, ?_⟩
      · constructor
        · intro h
          norm_num at *
        · intro h
          rfl
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h
            contradiction
          · intro h
            contradiction
        · refine ⟨?_, ?_⟩
          · constructor
            · intro h
              contradiction
            · intro h
              contradiction
          · constructor
            · intro h
              norm_num at *
            · intro h
              rfl

lemma diag_bits : (∀ i j : Fin 2, i = j ↔ (i,j) ∈ ({(0,0),(1,1)} : Finset (PairIndex 2))) :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨diag_cases.1,diag_cases.2.1⟩,
    Fin.forall_fin_two.mpr diag_cases.2.2⟩

lemma bell_sel : ∀ p : PairIndex 2, p.1 = p.2 ↔ p ∈ ({(0,0),(1,1)} : Finset (PairIndex 2)) :=
  fun p => diag_bits p.1 p.2
lemma bell_mem (p : PairIndex 2) : p ∈ modes bell ↔ bell p ≠ 0 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma diag_modes (p : PairIndex 2) : p ∈ modes bell ↔ p ∈ ({(0,0),(1,1)} : Finset (PairIndex 2)) :=
  (bell_mem p).trans ((bell_iff p).trans (bell_sel p))
lemma cross_iff (p : PairIndex 2) : cross p ≠ 0 ↔ p.1 ≠ p.2 := by
  constructor
  · intro h
    intro h1
    simp_all
  · intro h
    intro h1
    simp_all
lemma cross_sel : ∀ p : PairIndex 2, p.1 ≠ p.2 ↔ p ∈ ({(0,1),(1,0)} : Finset (PairIndex 2)) := by
  intro p
  constructor
  · intro h
    grind (splits := 4) (ematch := 3)
  · intro h
    intro h1
    grind (splits := 4) (ematch := 3)
lemma cross_mem (p : PairIndex 2) : p ∈ modes cross ↔ cross p ≠ 0 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma anti_modes (p : PairIndex 2) : p ∈ modes cross ↔ p ∈ ({(0,1),(1,0)} : Finset (PairIndex 2)) :=
  (cross_mem p).trans ((cross_iff p).trans (cross_sel p))

lemma bell_modes : modes bell = {(0,0),(1,1)} :=
  Finset.ext diag_modes
lemma cross_modes : modes cross = {(0,1),(1,0)} :=
  Finset.ext anti_modes
lemma deg_card : (Finset.image deg {(0,0),(1,1)}).card = 1 := by norm_num
lemma split_card : (Finset.image splitE {(0,1),(1,0)}).card = 2 := by norm_num
lemma two_cross : ({(0,1),(1,0)} : Finset (PairIndex 2)).card = 2 := by rfl

lemma cross_card : (modes cross).card = 2 :=
  (congrArg Finset.card cross_modes).trans two_cross
lemma bell_det : (coeff bell).det ≠ 0 := by
  intro h
  norm_num at *
lemma cross_det : (coeff cross).det ≠ 0 := by
  intro h
  norm_num at *
lemma full_rank (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det ≠ 0) : A.rank = 2 := by (rw [Matrix.rank_of_det_ne_zero] <;> solve_by_elim (maxDepth := 3))
lemma s_mul : s*s = 1/2 :=
  (pow_two s).symm.trans s_sq
lemma s_conj : (starRingEnd ℂ) s = s :=
  s_star
lemma s_half : (1/2:ℂ)*s+(1/2:ℂ)*s = s := by (field_simp (disch := (norm_num; done)) <;> ring)
attribute [local simp] s_mul s_conj s_half

lemma had_unitary_entries : ((had.conjTranspose * had) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ∧ (had.conjTranspose * had) 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ∧
    ((had.conjTranspose * had) 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ∧ (had.conjTranspose * had) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma had_unitary : ∀ i j, (had.conjTranspose * had) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr had_unitary_entries.1, Fin.forall_fin_two.mpr had_unitary_entries.2⟩
lemma rotated_entries : ((had * phiMinus * had.transpose) 0 0 = coeff cross 0 0 ∧ (had * phiMinus * had.transpose) 0 1 = coeff cross 0 1) ∧
    ((had * phiMinus * had.transpose) 1 0 = coeff cross 1 0 ∧ (had * phiMinus * had.transpose) 1 1 = coeff cross 1 1) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma rotated : ∀ i j, (had * phiMinus * had.transpose) i j = coeff cross i j :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr rotated_entries.1, Fin.forall_fin_two.mpr rotated_entries.2⟩
lemma bell_diag : aligned bell := by
  (
    intro h
    simp_all
  )
lemma offdiag : ¬aligned cross := by
  intro h
  have h_1 := by unfold SageAudit.Energy.aligned at h; exact h
  norm_num at *

theorem basis_energy (E : PairIndex d → ℝ) (p : PairIndex d) :
    (hamiltonian E).mulVec (Pi.single p 1) = Pi.single p (E p : ℂ) := by simp [SageAudit.Energy.hamiltonian]

theorem aligned_count (C : PairIndex d → ℂ) (E : PairIndex d → ℝ)
    (h : aligned C) (hE : Set.InjOn E {p | C p ≠ 0}) :
    ((Finset.univ.filter (fun p => C p ≠ 0)).image E).card = schmidtRank C :=
  let hn := SageAudit.Breakthroughs.schmidt_aligned_energy_count_eq_schmidt_rank
    (fun i => ‖C (i,i)‖)
  let hr := (congrArg Matrix.rank (diagonal_coeff C h)).trans (rank_filter _)
  (Finset.card_image_iff.mpr (mode_inj C E hE)).trans
    ((congrArg Finset.card (norm_modes C h)).trans
      (hn.trans ((congrArg Finset.card (norm_filter C)).trans hr.symm)))

theorem degenerate_bell :
    (∑ p, ‖bell p‖^2) = 1 ∧ aligned bell ∧
    (levels deg bell).card = 1 ∧ schmidtRank bell = 2 :=
  ⟨bell_norm, bell_diag,
    (congrArg (fun z => (Finset.image deg z).card) bell_modes).trans deg_card,
    full_rank _ bell_det⟩

lemma split_mode_count : (Finset.image splitE (modes cross)).card = (modes cross).card :=
  ((congrArg (fun z => (Finset.image splitE z).card) cross_modes).trans split_card).trans cross_card.symm
lemma inj_back (E : PairIndex d → ℝ) (C : PairIndex d → ℂ)
    (h : Set.InjOn E ↑(modes C)) : Set.InjOn E {p | C p ≠ 0} := by simp_all [SageAudit.Energy.modes]

lemma split_inj : Set.InjOn splitE {p | cross p ≠ 0} :=
  inj_back _ _ (Finset.card_image_iff.mp split_mode_count)

theorem rotated_counterexample :
    had.conjTranspose * had = 1 ∧ had * phiMinus * had.transpose = coeff cross ∧
    (∑ p, ‖cross p‖^2) = 1 ∧ ¬aligned cross ∧
    Set.InjOn splitE {p | cross p ≠ 0} ∧
    (levels splitE cross).card = 2 ∧ schmidtRank cross = 2 :=
  ⟨Matrix.ext had_unitary, Matrix.ext rotated, cross_norm, offdiag, split_inj,
    (congrArg (fun z => (Finset.image splitE z).card) cross_modes).trans split_card,
    full_rank _ cross_det⟩
end SageAudit.Energy
