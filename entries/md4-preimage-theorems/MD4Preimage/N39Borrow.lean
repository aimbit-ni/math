-- SPDX-License-Identifier: MIT
import MD4Preimage.Spec

/-!
# `MD4Preimage.N39Borrow`

39-step parallel-prefix Kogge-Stone borrow filter and bijective `(u, v)` submask parameterization.
-/

namespace MD4Preimage

/-! ## 2. Theorem 1 — 39-Step Parallel-Prefix Borrow Filter and Bijective Parameterization -/

structure N39Core where
  U : BitVec 32
  V : BitVec 32
  Y : BitVec 32
  c : BitVec 32
  deriving DecidableEq, Repr

/-- Single bit-propagation step `b ↦ ((G ||| (P &&& b)) <<< 1)` (`b_0 = 0, b_{j+1} = G_j ∨ (P_j ∧ b_j)`). -/
def recStep (G P b : BitVec 32) : BitVec 32 := (G ||| (P &&& b)) <<< 1

def recIter (G P : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => recStep G P (recIter G P k)

/-- Sequential 32-bit borrow recurrence `b_0 = 0, b_{j+1} = G_j ∨ (P_j ∧ b_j)`. -/
def recBorrow (U V : BitVec 32) : BitVec 32 :=
  recIter (~~~U &&& V) (~~~U ||| V) 32

/-- Five-stage Kogge-Stone parallel-prefix borrow circuit (`sh = 1, 2, 4, 8, 16`). -/
def ksBorrow (U V : BitVec 32) : BitVec 32 :=
  let G0 := ~~~U &&& V
  let P0 := ~~~U ||| V
  let G1 := G0 ||| (P0 &&& (G0 <<< 1))
  let P1 := P0 &&& (P0 <<< 1)
  let G2 := G1 ||| (P1 &&& (G1 <<< 2))
  let P2 := P1 &&& (P1 <<< 2)
  let G3 := G2 ||| (P2 &&& (G2 <<< 4))
  let P3 := P2 &&& (P2 <<< 4)
  let G4 := G3 ||| (P3 &&& (G3 <<< 8))
  let P4 := P3 &&& (P3 <<< 8)
  let G5 := G4 ||| (P4 &&& (G4 <<< 16))
  G5 <<< 1

def n39CoreSolves (sys : N39Core) (Q15 Q13 : BitVec 32) : Prop :=
  Q13 = sys.U - MAJ sys.c Q15 sys.Y ∧ MAJ Q15 sys.Y Q13 = sys.V

def ksFilterOk (sys : N39Core) : Prop :=
  (sys.V ^^^ sys.Y) &&& (sys.U ^^^ sys.V ^^^ sys.c ^^^ ksBorrow sys.U sys.V) = 0#32

def isSubmask (u F : BitVec 32) : Prop := (u &&& ~~~F) = 0#32

def n39E (sys : N39Core) : BitVec 32 := ~~~(sys.c ^^^ sys.Y)
def n39X (sys : N39Core) : BitVec 32 := sys.U ^^^ sys.c ^^^ sys.Y ^^^ ksBorrow sys.U sys.V
def F_free (sys : N39Core) : BitVec 32 := n39E sys &&& ~~~(n39X sys)
def F_br (sys : N39Core) : BitVec 32 := ~~~(n39E sys) &&& ~~~(n39X sys)

def Q13_of (sys : N39Core) (v : BitVec 32) : BitVec 32 :=
  (n39E sys &&& (sys.U ^^^ sys.c ^^^ ksBorrow sys.U sys.V)) |||
  (~~~(n39E sys) &&& n39X sys &&& sys.V) ||| v

def Q15_of (sys : N39Core) (u v : BitVec 32) : BitVec 32 :=
  (sys.V &&& ~~~(F_free sys ||| F_br sys)) ||| (F_br sys ^^^ v) ||| u

structure SubmaskPair where
  u : BitVec 32
  v : BitVec 32
  deriving DecidableEq, Repr

def muR2 (r : Nat) (c : BitVec 32) : BitVec 32 := rotr32 c r - c - c - K2

structure N39Cand where
  c : BitVec 32
  Q31 : BitVec 32
  u : BitVec 32
  v : BitVec 32
  deriving DecidableEq, Repr

/-- Build the 39-step Round-2 core `(U, V, Y, c)`, full block `M`, `Q_{27}`, and `M_{15}` (Section 3). -/
def buildN39 (dm : Bool) (iv T : State) (cand : N39Cand) :
    N39Core × Block × BitVec 32 × BitVec 32 :=
  let c := cand.c
  let Q31 := cand.Q31
  let mu3 := muR2 3 c
  let mu5 := muR2 5 c
  let mu9 := muR2 9 c
  let tw := termWin dm 39 iv T
  let Q35 := tw.qm4; let Q36 := tw.qm3; let Q37 := tw.qm2; let Q38 := tw.qm1
  let Q34 := rotr32 Q38 11 - XOR3 Q37 Q36 Q35 - mu5 - K3
  let Q33 := rotr32 Q37 9  - XOR3 Q36 Q35 Q34 - mu9 - K3
  let Q32 := rotr32 Q36 3  - XOR3 Q35 Q34 Q33 - mu3 - K3
  let M12 := rotr32 Q35 15 - XOR3 Q34 Q33 Q32 - Q31 - K3
  let M4  := rotr32 Q34 11 - c - XOR3 Q33 Q32 Q31 - K3
  let M8  := rotr32 Q33 9  - c - XOR3 Q32 Q31 c - K3
  let M0  := rotr32 Q32 3  - c - Q31 - K3
  let Mbase : Block := fun i =>
    match i.val with
    | 0 => M0 | 1 => mu3 | 2 => mu3 | 3 => mu3
    | 4 => M4 | 5 => mu5 | 6 => mu5 | 7 => mu5
    | 8 => M8 | 9 => mu9 | 10 => mu9 | 11 => mu9
    | 12 => M12 | _ => 0#32
  let w13 := runFwd 0 13 (QWin.ofIV iv) Mbase -- `(Q_9, Q_10, Q_11, Q_12)`
  let Q9 := w13.qm4; let Q10 := w13.qm3; let Q11 := w13.qm2; let Q12 := w13.qm1
  let Y := rotr32 c 9 - c - M8 - K2
  let U := rotr32 c 5 - M4 - K2
  let V := rotr32 c 3 - Q12 - M0 - K2
  let sys : N39Core := ⟨U, V, Y, c⟩
  let Q13 := Q13_of sys cand.v
  let Q15 := Q15_of sys cand.u cand.v
  let M13 := phi 13 Q9 Q10 Q11 Q12 Q13
  let M14 := phi 14 Q10 Q11 Q12 Q13 Y
  let M15 := phi 15 Q11 Q12 Q13 Y Q15
  let M : Block := ((Mbase.set ⟨13, by decide⟩ M13).set ⟨14, by decide⟩ M14).set ⟨15, by decide⟩ M15
  let Q19 := rotl32 (Q15 + c + M12 + K2) 13
  let Q23 := rotl32 (Q19 + c + M13 + K2) 13
  let Q27 := rotl32 (Q23 + c + M14 + K2) 13
  (sys, M, Q27, M15)

def ksShifted (g0 p0 : BitVec 32) : BitVec 32 :=
  let g1 := g0 ||| (p0 &&& (g0 <<< 1))
  let p1 := p0 &&& (p0 <<< 1)
  let g2 := g1 ||| (p1 &&& (g1 <<< 2))
  let p2 := p1 &&& (p1 <<< 2)
  let g3 := g2 ||| (p2 &&& (g2 <<< 4))
  let p3 := p2 &&& (p2 <<< 4)
  let g4 := g3 ||| (p3 &&& (g3 <<< 8))
  let p4 := p3 &&& (p3 <<< 8)
  g4 ||| (p4 &&& (g4 <<< 16))

theorem shift1_recStep (G P x : BitVec 32) :
    recStep G P x = (G <<< 1) ||| ((P <<< 1) &&& (x <<< 1)) := by
      first | try dsimp [MD4Preimage.recStep] at *; try simp only [MD4Preimage.recStep] at *; have h_ones : (0xffffffff#32 : BitVec 32) = ~~~0#32 := by decide; have h_bf : (0xffffffbf#32 : BitVec 32) = ~~~0x40#32 := by decide; try rw [h_ones] at *; try rw [h_bf] at *; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi] at *; generalize (G.getLsbD i) = _gb0 at *; generalize (P.getLsbD i) = _gb1 at *; generalize (x.getLsbD i) = _gb2 at *; cases _gb0 <;> cases _gb1 <;> cases _gb2 <;> grind
      (ext i hi; simp +zetaDelta only [BitVec.getElem_and, BitVec.getElem_or] at *; grind)

theorem shift_or_and_step (g p x : BitVec 32) (s : Nat) :
    ((g ||| (p &&& (x <<< s))) <<< s) = (g <<< s) ||| ((p <<< s) &&& (x <<< (s + s))) := by grind (splits := 4) (ematch := 3)

theorem bool_prefix_assoc (g p gs ps bs : BitVec 32) :
    g ||| (p &&& (gs ||| (ps &&& bs))) = (g ||| (p &&& gs)) ||| ((p &&& ps) &&& bs) := by grind (splits := 4) (ematch := 3)

theorem ks_double (b g p : BitVec 32) (s : Nat) (h : b = g ||| (p &&& (b <<< s))) :
    b = (g ||| (p &&& (g <<< s))) ||| ((p &&& (p <<< s)) &&& (b <<< (s + s))) := by grind (splits := 4) (ematch := 3)

theorem bv_shiftLeft_32 (x : BitVec 32) : x <<< 32 = 0#32 := by norm_num
theorem bv_and_zero_or (g p : BitVec 32) : g ||| (p &&& 0#32) = g := by norm_num

theorem shift1_stage_comm (g p : BitVec 32) (s : Nat) :
    ((g ||| (p &&& (g <<< s))) <<< 1) =
      (g <<< 1) ||| ((p <<< 1) &&& ((g <<< 1) <<< s)) := by grind (splits := 4) (ematch := 3)

theorem shift1_prop_comm (p : BitVec 32) (s : Nat) :
    ((p &&& (p <<< s)) <<< 1) = (p <<< 1) &&& ((p <<< 1) <<< s) := by grind (splits := 4) (ematch := 3)

theorem ksBorrow_eq_ksShifted (U V : BitVec 32) :
    ksBorrow U V = ksShifted ((~~~U &&& V) <<< 1) ((~~~U ||| V) <<< 1) := by (dsimp [MD4Preimage.ksBorrow, MD4Preimage.ksShifted]; simp only [MD4Preimage.shift1_stage_comm, MD4Preimage.shift1_prop_comm])

theorem ks_5stages_fp (g0 p0 b : BitVec 32) (h : b = g0 ||| (p0 &&& (b <<< 1))) :
    b = ksShifted g0 p0 := by (dsimp [MD4Preimage.ksShifted]; have h1 := MD4Preimage.ks_double b g0 p0 1 h; have h2 := MD4Preimage.ks_double b _ _ 2 h1; have h3 := MD4Preimage.ks_double b _ _ 4 h2; have h4 := MD4Preimage.ks_double b _ _ 8 h3; have h5 := MD4Preimage.ks_double b _ _ 16 h4; simpa only [Nat.reduceAdd, MD4Preimage.bv_shiftLeft_32, MD4Preimage.bv_and_zero_or] using h5)

theorem ksBorrow_eq_of_fp (U V b : BitVec 32)
    (h : b = recStep (~~~U &&& V) (~~~U ||| V) b) :
    b = ksBorrow U V := by (rw [MD4Preimage.shift1_recStep] at h; rw [MD4Preimage.ks_5stages_fp _ _ _ h, MD4Preimage.ksBorrow_eq_ksShifted])

theorem recStep_xor (G P a b : BitVec 32) :
    recStep G P a ^^^ recStep G P b = ((~~~G &&& P) &&& (a ^^^ b)) <<< 1 := by
      first | try dsimp [MD4Preimage.recStep] at *; try simp only [MD4Preimage.recStep] at *; have h_ones : (0xffffffff#32 : BitVec 32) = ~~~0#32 := by decide; have h_bf : (0xffffffbf#32 : BitVec 32) = ~~~0x40#32 := by decide; try rw [h_ones] at *; try rw [h_bf] at *; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi] at *; generalize (G.getLsbD i) = _gb0 at *; generalize (P.getLsbD i) = _gb1 at *; generalize (a.getLsbD i) = _gb2 at *; generalize (b.getLsbD i) = _gb3 at *; cases _gb0 <;> cases _gb1 <;> cases _gb2 <;> cases _gb3 <;> grind
      (ext i hi; simp +zetaDelta only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not] at *; grind)

theorem lowZero_zero (d : BitVec 32) : ((d >>> 0) <<< 0) = d := by norm_num

theorem lowZero_step (m d : BitVec 32) (k : Nat) (hd : (d >>> k) <<< k = d) :
    ((((m &&& d) <<< 1) >>> (k + 1)) <<< (k + 1)) = ((m &&& d) <<< 1) := by grind

theorem recIter_diff_lowZero (G P : BitVec 32) (k : Nat) :
    (((recIter G P (k + 1) ^^^ recIter G P k) >>> k) <<< k) =
      (recIter G P (k + 1) ^^^ recIter G P k) := by
        induction' k with k ih
        · norm_num
        · grind [MD4Preimage.recIter, MD4Preimage.lowZero_step, MD4Preimage.recStep_xor]

theorem lowZero_32_eq_zero (d : BitVec 32) (hd : ((d >>> 32) <<< 32) = d) : d = 0#32 := by grind (splits := 4) (ematch := 3)
theorem xor_eq_zero_iff (a b : BitVec 32) : (a ^^^ b) = 0#32 ↔ a = b := by
  constructor
  · intro h
    (apply BitVec.eq_of_getLsbD_eq; intro bi _; have bvp0 : (((a).getLsbD bi).toNat + ((b).getLsbD bi).toNat) % 2 = 0 := (by have bve := congrArg (fun v => v.getLsbD bi) h; simp at bve; generalize ((a).getLsbD bi) = bvz0 at bve ⊢; generalize ((b).getLsbD bi) = bvz1 at bve ⊢; revert bve; cases bvz0 <;> cases bvz1 <;> decide); have bvgoal : (((a).getLsbD bi).toNat + ((b).getLsbD bi).toNat) % 2 = 0 := (by omega); generalize ((a).getLsbD bi) = bvg0 at bvgoal ⊢; generalize ((b).getLsbD bi) = bvg1 at bvgoal ⊢; revert bvgoal; cases bvg0 <;> cases bvg1 <;> decide)
  · intro h
    subst h
    norm_num

theorem recBorrow_fp (U V : BitVec 32) :
    recBorrow U V = recStep (~~~U &&& V) (~~~U ||| V) (recBorrow U V) := by (dsimp [MD4Preimage.recBorrow]; have h32 := MD4Preimage.recIter_diff_lowZero (~~~U &&& V) (~~~U ||| V) 32; have hz := MD4Preimage.lowZero_32_eq_zero _ h32; exact ((MD4Preimage.xor_eq_zero_iff _ _).mp hz).symm)

theorem bool_atLeastTwo_sub_borrow (u m b : Bool) :
    (u ^^ m ^^ b).atLeastTwo m b = ((!u && m) || ((!u || m) && b)) := by grind (splits := 4) (ematch := 3)

theorem carry_eq_getLsbD_xor_of_add (q m U : BitVec 32) (h : q + m = U) (i : Nat) (hi : i < 32) :
    BitVec.carry i q m false = (U ^^^ m ^^^ q).getLsbD i := by
      subst h
      (simp only [BitVec.getLsbD_xor, BitVec.getLsbD_add hi]; grind)

theorem recStep_getLsbD_zero (G P b : BitVec 32) :
    (recStep G P b).getLsbD 0 = false := by simp_all [MD4Preimage.recStep]

theorem recStep_getLsbD_succ (G P b : BitVec 32) (j : Nat) (hj : j + 1 < 32) :
    (recStep G P b).getLsbD (j + 1) = (G.getLsbD j || (P.getLsbD j && b.getLsbD j)) := by grind [MD4Preimage.recStep]

theorem sub_borrow_bit_zero (U m : BitVec 32) :
    (U ^^^ m ^^^ (U - m)).getLsbD 0 =
      (recStep (~~~U &&& m) (~~~U ||| m) (U ^^^ m ^^^ (U - m))).getLsbD 0 := by (have _hadd : (U - m) + m = U := (by bv_omega); rw [← MD4Preimage.carry_eq_getLsbD_xor_of_add (U - m) m U _hadd 0 (by decide), BitVec.carry_zero, MD4Preimage.recStep_getLsbD_zero])

theorem sub_borrow_bit_succ (U m : BitVec 32) (j : Nat) (hj : j + 1 < 32) :
    (U ^^^ m ^^^ (U - m)).getLsbD (j + 1) =
      (recStep (~~~U &&& m) (~~~U ||| m) (U ^^^ m ^^^ (U - m))).getLsbD (j + 1) := by (have _hadd : (U - m) + m = U := (by bv_omega); rw [← MD4Preimage.carry_eq_getLsbD_xor_of_add (U - m) m U _hadd (j + 1) (by omega), BitVec.carry_succ, MD4Preimage.recStep_getLsbD_succ (~~~U &&& m) (~~~U ||| m) (U ^^^ m ^^^ (U - m)) j (by omega), MD4Preimage.carry_eq_getLsbD_xor_of_add (U - m) m U _hadd j (by omega)]; have _hdj : decide (j < 32) = true := decide_eq_true (by omega); simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_xor, _hdj, Bool.true_and]; grind [MD4Preimage.bool_atLeastTwo_sub_borrow])

theorem sub_imp_borrow_fp (U m q : BitVec 32) (h : q = U - m) :
    (U ^^^ m ^^^ q) = recStep (~~~U &&& m) (~~~U ||| m) (U ^^^ m ^^^ q) := by
      subst h
      (apply BitVec.eq_of_getLsbD_eq; intro _bi _bhi; rcases _bi with _ | _j; (next => exact MD4Preimage.sub_borrow_bit_zero U m); (next => exact MD4Preimage.sub_borrow_bit_succ U m _j (by omega)))

theorem xor_triple_cancel (U m q : BitVec 32) : U ^^^ m ^^^ (U ^^^ m ^^^ q) = q := by (apply BitVec.eq_of_getLsbD_eq; intro bi _; simp; generalize ((U).getLsbD bi) = bvg0; generalize ((m).getLsbD bi) = bvg1; generalize ((q).getLsbD bi) = bvg2; cases bvg0 <;> cases bvg1 <;> cases bvg2 <;> decide)

theorem carry_eq_beta_zero (U m beta : BitVec 32)
    (hfp : beta = recStep (~~~U &&& m) (~~~U ||| m) beta) :
    BitVec.carry 0 (U ^^^ m ^^^ beta) m false = beta.getLsbD 0 := by (rw [BitVec.carry_zero]; have _h0 := congrArg (fun z => z.getLsbD 0) hfp; simpa only [MD4Preimage.recStep_getLsbD_zero] using _h0.symm)

theorem carry_eq_beta_succ (U m beta : BitVec 32)
    (hfp : beta = recStep (~~~U &&& m) (~~~U ||| m) beta)
    (j : Nat) (hj : j + 1 < 32)
    (ih : BitVec.carry j (U ^^^ m ^^^ beta) m false = beta.getLsbD j) :
    BitVec.carry (j + 1) (U ^^^ m ^^^ beta) m false = beta.getLsbD (j + 1) := by
      (rw [BitVec.carry_succ]; have _hj := congrArg (fun (z : BitVec 32) => z.getLsbD (j + 1)) hfp; try dsimp only at _hj; rw [_hj, MD4Preimage.recStep_getLsbD_succ (~~~U &&& m) (~~~U ||| m) beta j (by omega)]; have _hdj : decide (j < 32) = true := decide_eq_true (by omega); simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, _hdj, Bool.true_and]; first | exact MD4Preimage.bool_atLeastTwo_sub_borrow _ _ _ | grind [MD4Preimage.bool_atLeastTwo_sub_borrow])
      (
        have fact2 : (recStep (~~~U &&& m) (~~~U ||| m) beta).getLsbD (j + 1) =   ((~~~U &&& m).getLsbD j || (~~~U ||| m).getLsbD j && beta.getLsbD j) := by (apply MD4Preimage.recStep_getLsbD_succ <;> assumption)
        have fact3 : recStep (~~~U &&& m) (~~~U ||| m) beta = (~~~U &&& m) <<< 1 ||| (~~~U ||| m) <<< 1 &&& beta <<< 1 := by (apply MD4Preimage.shift1_recStep <;> first | assumption | (solve_by_elim (maxDepth := 3)) | linarith | positivity | omega | (norm_num; done) | fun_prop | (intros; positivity) | (norm_cast; exact le_top) | ((first | apply pow_pos | apply pow_le_one₀ | apply one_le_pow₀) <;> linarith) | skip)
      )
      grind (splits := 4) (ematch := 3)

theorem carry_eq_beta_of_fp (U m beta : BitVec 32)
    (hfp : beta = recStep (~~~U &&& m) (~~~U ||| m) beta) (i : Nat) (hi : i < 32) :
    BitVec.carry i (U ^^^ m ^^^ beta) m false = beta.getLsbD i := by (induction' i with _j _ih; (next => exact MD4Preimage.carry_eq_beta_zero U m beta hfp); (next => exact MD4Preimage.carry_eq_beta_succ U m beta hfp _j (by omega) (_ih (by omega))))

theorem borrow_fp_imp_add (U m beta : BitVec 32)
    (hfp : beta = recStep (~~~U &&& m) (~~~U ||| m) beta) :
    (U ^^^ m ^^^ beta) + m = U := by (apply BitVec.eq_of_getLsbD_eq; intro _bi _bhi; rw [BitVec.getLsbD_add _bhi, MD4Preimage.carry_eq_beta_of_fp U m beta hfp _bi _bhi]; simp only [BitVec.getLsbD_xor]; grind)

theorem borrow_fp_imp_sub (U m beta : BitVec 32)
    (hfp : beta = recStep (~~~U &&& m) (~~~U ||| m) beta) :
    U ^^^ m ^^^ beta = U - m := by (have _h := MD4Preimage.borrow_fp_imp_add U m beta hfp; bv_omega)

theorem n39_maj_borrow_subst (U V Y c Q15 Q13 beta : BitVec 32)
    (hq : Q13 = U ^^^ MAJ c Q15 Y ^^^ beta)
    (hV : MAJ Q15 Y Q13 = V) :
    recStep (~~~U &&& MAJ c Q15 Y) (~~~U ||| MAJ c Q15 Y) beta =
      recStep (~~~U &&& V) (~~~U ||| V) beta := by
        subst hq
        subst hV
        simp [MD4Preimage.recStep]
        grind [MD4Preimage.MAJ]

theorem n39_bitwise_feasible (U V Y c Q15 Q13 b : BitVec 32)
    (hq : Q13 = U ^^^ MAJ c Q15 Y ^^^ b)
    (hV : MAJ Q15 Y Q13 = V) :
    (V ^^^ Y) &&& (U ^^^ V ^^^ c ^^^ b) = 0#32 := by
      subst hq
      subst hV
      first | try dsimp [MD4Preimage.MAJ] at *; try simp only [MD4Preimage.MAJ] at *; have h_ones : (0xffffffff#32 : BitVec 32) = ~~~0#32 := by decide; have h_bf : (0xffffffbf#32 : BitVec 32) = ~~~0x40#32 := by decide; try rw [h_ones] at *; try rw [h_bf] at *; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi] at *; generalize (U.getLsbD i) = _gb0 at *; generalize (Y.getLsbD i) = _gb1 at *; generalize (c.getLsbD i) = _gb2 at *; generalize (Q15.getLsbD i) = _gb3 at *; generalize (b.getLsbD i) = _gb4 at *; cases _gb0 <;> cases _gb1 <;> cases _gb2 <;> cases _gb3 <;> cases _gb4 <;> grind
      (ext i hi; simp +zetaDelta only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_zero] at *; grind)

theorem n39_bool_param_table (bu bv_t by_t bc bb bum bvm : Bool) :
    let e := !(bc ^^ by_t)
    let x := bu ^^ bc ^^ by_t ^^ bb
    let ff := e && !x
    let fb := !e && !x
    let q13 := (e && (bu ^^ bc ^^ bb)) || (!e && x && bv_t) || bvm
    let q15 := (bv_t && !(ff || fb)) || (fb ^^ bvm) || bum
    let m := (bc && q15) || (bc && by_t) || (q15 && by_t)
    let majV := (q15 && by_t) || (q15 && q13) || (by_t && q13)
    (((bv_t ^^ by_t) && (bu ^^ bv_t ^^ bc ^^ bb)) = false →
      (bum && !ff) = false →
      (bvm && !fb) = false →
      q13 = (bu ^^ m ^^ bb) ∧ majV = bv_t) := by
        intro e
        intro x
        intro ff
        intro fb
        intro q13
        intro q15
        intro m
        intro majV
        intro h
        intro h1
        intro h2
        refine ⟨?_, ?_⟩
        · (revert bu bv_t by_t bc bb bum bvm; decide +kernel)
        · (revert bu bv_t by_t bc bb bum bvm; decide +kernel)

theorem n39_param_bitwise_q13_and_maj (sys : N39Core) (u v : BitVec 32)
    (hok : ksFilterOk sys)
    (hu : isSubmask u (F_free sys))
    (hv : isSubmask v (F_br sys)) :
    Q13_of sys v = sys.U ^^^ MAJ sys.c (Q15_of sys u v) sys.Y ^^^ ksBorrow sys.U sys.V ∧
    MAJ (Q15_of sys u v) sys.Y (Q13_of sys v) = sys.V := by
      refine ⟨?_, ?_⟩
      · (apply BitVec.eq_of_getLsbD_eq; intro _bi _bhi; have _h0 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hok; have _h1 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hu; have _h2 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hv; dsimp [MD4Preimage.ksFilterOk, MD4Preimage.isSubmask, MD4Preimage.Q13_of, MD4Preimage.Q15_of, MD4Preimage.F_free, MD4Preimage.F_br, MD4Preimage.n39E, MD4Preimage.n39X, MD4Preimage.MAJ] at *; have _hd : decide (_bi < 32) = true := decide_eq_true _bhi; have _hz : (0#32 : BitVec 32).getLsbD _bi = false := (by simp); simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, _hd, _hz, Bool.true_and] at *; have _ht := MD4Preimage.n39_bool_param_table (sys.U.getLsbD _bi) (sys.V.getLsbD _bi) (sys.Y.getLsbD _bi) (sys.c.getLsbD _bi) ((MD4Preimage.ksBorrow sys.U sys.V).getLsbD _bi) (u.getLsbD _bi) (v.getLsbD _bi) _h0 _h1 _h2; first | exact _ht.1 | exact _ht.2)
      · (apply BitVec.eq_of_getLsbD_eq; intro _bi _bhi; have _h0 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hok; have _h1 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hu; have _h2 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hv; dsimp [MD4Preimage.ksFilterOk, MD4Preimage.isSubmask, MD4Preimage.Q13_of, MD4Preimage.Q15_of, MD4Preimage.F_free, MD4Preimage.F_br, MD4Preimage.n39E, MD4Preimage.n39X, MD4Preimage.MAJ] at *; have _hd : decide (_bi < 32) = true := decide_eq_true _bhi; have _hz : (0#32 : BitVec 32).getLsbD _bi = false := (by simp); simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, _hd, _hz, Bool.true_and] at *; have _ht := MD4Preimage.n39_bool_param_table (sys.U.getLsbD _bi) (sys.V.getLsbD _bi) (sys.Y.getLsbD _bi) (sys.c.getLsbD _bi) ((MD4Preimage.ksBorrow sys.U sys.V).getLsbD _bi) (u.getLsbD _bi) (v.getLsbD _bi) _h0 _h1 _h2; first | exact _ht.1 | exact _ht.2)

theorem n39_param_inj_v (sys : N39Core) (v1 v2 : BitVec 32)
    (hv1 : isSubmask v1 (F_br sys))
    (hv2 : isSubmask v2 (F_br sys))
    (h13 : Q13_of sys v1 = Q13_of sys v2) :
    v1 = v2 := by (try dsimp [MD4Preimage.Q13_of, MD4Preimage.Q15_of, MD4Preimage.F_free, MD4Preimage.F_br, MD4Preimage.n39E, MD4Preimage.n39X, MD4Preimage.ksFilterOk, MD4Preimage.isSubmask, MD4Preimage.MAJ, MD4Preimage.IF, MD4Preimage.XOR3, MD4Preimage.neg1] at *; apply BitVec.eq_of_getLsbD_eq; intro _bi _bhi; try (have _hp0 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hv1); try (have _hp1 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hv2); try (have _hp2 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) h13); simp [_bhi] at *; grind (splits := 32))

theorem n39_bool_inj_u (e x vs vm u1 u2 : Bool) :
    let ff := e && !x
    let fb := !e && !x
    ((u1 && !ff) = false →
      (u2 && !ff) = false →
      (vm && !fb) = false →
      ((vs && !(ff || fb)) || (fb ^^ vm) || u1) =
        ((vs && !(ff || fb)) || (fb ^^ vm) || u2) →
      u1 = u2) := by
        intro ff
        intro fb
        intro h
        intro h1
        intro h2
        intro h3
        (revert e x vs vm u1 u2; decide +kernel)

theorem n39_param_inj_u (sys : N39Core) (u1 u2 v : BitVec 32)
    (hu1 : isSubmask u1 (F_free sys))
    (hu2 : isSubmask u2 (F_free sys))
    (hv  : isSubmask v  (F_br sys))
    (h15 : Q15_of sys u1 v = Q15_of sys u2 v) :
    u1 = u2 := by (apply BitVec.eq_of_getLsbD_eq; intro _bi _bhi; have _h0 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hu1; have _h1 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hu2; have _h2 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hv; have _h3 := congrArg (fun z : BitVec 32 => z.getLsbD _bi) h15; dsimp [MD4Preimage.Q15_of, MD4Preimage.F_free, MD4Preimage.F_br] at *; have _hd : decide (_bi < 32) = true := decide_eq_true _bhi; have _hz : (0#32 : BitVec 32).getLsbD _bi = false := (by simp); simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, _hd, _hz, Bool.true_and] at *; exact MD4Preimage.n39_bool_inj_u ((MD4Preimage.n39E sys).getLsbD _bi) ((MD4Preimage.n39X sys).getLsbD _bi) (sys.V.getLsbD _bi) (v.getLsbD _bi) (u1.getLsbD _bi) (u2.getLsbD _bi) _h0 _h1 _h2 _h3)

theorem n39_param_surj_q13 (sys : N39Core) (Q15 Q13 : BitVec 32)
    (hq : Q13 = sys.U ^^^ MAJ sys.c Q15 sys.Y ^^^ ksBorrow sys.U sys.V)
    (hV : MAJ Q15 sys.Y Q13 = sys.V) :
    Q13 = Q13_of sys (Q13 &&& F_br sys) := by
      subst hq
      (cases sys; dsimp at *)
      rename_i U V Y c
      (try dsimp [MD4Preimage.Q13_of, MD4Preimage.Q15_of, MD4Preimage.F_free, MD4Preimage.F_br, MD4Preimage.n39E, MD4Preimage.n39X, MD4Preimage.ksFilterOk, MD4Preimage.isSubmask, MD4Preimage.MAJ, MD4Preimage.IF, MD4Preimage.XOR3, MD4Preimage.neg1] at *; generalize (MD4Preimage.ksBorrow _ _) = _ksb at *; apply BitVec.eq_of_getLsbD_eq; intro _bi _bhi; try (have := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hV); simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, _bhi] at *; grind)

theorem n39_param_surj_q15 (sys : N39Core) (Q15 Q13 : BitVec 32)
    (hq : Q13 = sys.U ^^^ MAJ sys.c Q15 sys.Y ^^^ ksBorrow sys.U sys.V)
    (hV : MAJ Q15 sys.Y Q13 = sys.V) :
    Q15 = Q15_of sys (Q15 &&& F_free sys) (Q13 &&& F_br sys) := by
      subst hq
      have fact1 : ksBorrow sys.U sys.V = ksShifted ((~~~sys.U &&& sys.V) <<< 1) ((~~~sys.U ||| sys.V) <<< 1) := by (apply MD4Preimage.ksBorrow_eq_ksShifted <;> first | assumption | (solve_by_elim (maxDepth := 3)) | linarith | positivity | omega | (norm_num; done) | fun_prop | (intros; positivity) | (norm_cast; exact le_top) | ((first | apply pow_pos | apply pow_le_one₀ | apply one_le_pow₀) <;> linarith) | skip)
      simp_all
      (cases sys; dsimp at *)
      rename_i U V Y c
      (try dsimp [MD4Preimage.Q13_of, MD4Preimage.Q15_of, MD4Preimage.F_free, MD4Preimage.F_br, MD4Preimage.n39E, MD4Preimage.n39X, MD4Preimage.ksFilterOk, MD4Preimage.isSubmask, MD4Preimage.MAJ, MD4Preimage.IF, MD4Preimage.XOR3, MD4Preimage.neg1] at *; generalize (MD4Preimage.ksBorrow _ _) = _ksb at *; apply BitVec.eq_of_getLsbD_eq; intro _bi _bhi; try (have := congrArg (fun z : BitVec 32 => z.getLsbD _bi) hV); try (have := congrArg (fun z : BitVec 32 => z.getLsbD _bi) fact1); simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, _bhi] at *; grind)

theorem submask_and_self (x F : BitVec 32) : isSubmask (x &&& F) F := by grind [MD4Preimage.isSubmask]
theorem submask_zero (F : BitVec 32) : isSubmask 0#32 F := by (ext i hi; simp +zetaDelta only [BitVec.getElem_and] at *; grind)

/-- Theorem 1 (Prefix Circuit): The 5-stage Kogge-Stone circuit `ksBorrow` equals the sequential
borrow recurrence `recBorrow` and satisfies `b = ((G ||| (P &&& b)) <<< 1)` across all 32 bits. -/
theorem thm1_ksBorrow_eq_recBorrow (U V : BitVec 32) :
    ksBorrow U V = recBorrow U V ∧
    ksBorrow U V = recStep (~~~U &&& V) (~~~U ||| V) (ksBorrow U V) := by
      refine ⟨?_, ?_⟩
      · (have hfp := MD4Preimage.recBorrow_fp U V; have heq := (MD4Preimage.ksBorrow_eq_of_fp U V (MD4Preimage.recBorrow U V) hfp).symm; exact heq)
      · (have hfp := MD4Preimage.recBorrow_fp U V; have heq := (MD4Preimage.ksBorrow_eq_of_fp U V (MD4Preimage.recBorrow U V) hfp).symm; first | exact heq | (rw [heq]; exact hfp) | exact ⟨heq, by rw [heq]; exact hfp⟩)

theorem n39CoreSolves_imp_ks_xor (sys : N39Core) (Q15 Q13 : BitVec 32)
    (hsol : n39CoreSolves sys Q15 Q13) :
    Q13 = sys.U ^^^ MAJ sys.c Q15 sys.Y ^^^ ksBorrow sys.U sys.V ∧
    MAJ Q15 sys.Y Q13 = sys.V := by
      refine ⟨?_, ?_⟩
      · (rcases hsol with ⟨_h1, _h2⟩; have _hfp1 := MD4Preimage.sub_imp_borrow_fp sys.U (MD4Preimage.MAJ sys.c Q15 sys.Y) Q13 _h1; have _hq1 := (MD4Preimage.xor_triple_cancel sys.U (MD4Preimage.MAJ sys.c Q15 sys.Y) Q13).symm; have _hfp2 := _hfp1.trans (MD4Preimage.n39_maj_borrow_subst sys.U sys.V sys.Y sys.c Q15 Q13 (sys.U ^^^ MD4Preimage.MAJ sys.c Q15 sys.Y ^^^ Q13) _hq1 _h2); have _hb := MD4Preimage.ksBorrow_eq_of_fp sys.U sys.V _ _hfp2; exact (_hb ▸ _hq1))
      · (rcases hsol with ⟨_h1, _h2⟩; have _hfp1 := MD4Preimage.sub_imp_borrow_fp sys.U (MD4Preimage.MAJ sys.c Q15 sys.Y) Q13 _h1; have _hq1 := (MD4Preimage.xor_triple_cancel sys.U (MD4Preimage.MAJ sys.c Q15 sys.Y) Q13).symm; have _hfp2 := _hfp1.trans (MD4Preimage.n39_maj_borrow_subst sys.U sys.V sys.Y sys.c Q15 Q13 (sys.U ^^^ MD4Preimage.MAJ sys.c Q15 sys.Y ^^^ Q13) _hq1 _h2); have _hb := MD4Preimage.ksBorrow_eq_of_fp sys.U sys.V _ _hfp2; exact _h2)

/-- Theorem 1.1 (Exact 32-Bit Feasibility): System (7) admits a solution `(Q_15, Q_13)`
if and only if the Kogge-Stone borrow filter (8) vanishes. -/
theorem thm1_core_feasibility_iff (sys : N39Core) :
    (∃ Q15 Q13 : BitVec 32, n39CoreSolves sys Q15 Q13) ↔ ksFilterOk sys := by
      constructor
      · intro h
        obtain ⟨Q15, hw⟩ := h
        obtain ⟨Q13, hww⟩ := hw
        (rcases MD4Preimage.n39CoreSolves_imp_ks_xor sys Q15 Q13 hww with ⟨_hq, _hV⟩; exact MD4Preimage.n39_bitwise_feasible sys.U sys.V sys.Y sys.c Q15 Q13 (MD4Preimage.ksBorrow sys.U sys.V) _hq _hV)
      · intro h
        (rcases MD4Preimage.n39_param_bitwise_q13_and_maj sys 0#32 0#32 h (MD4Preimage.submask_zero _) (MD4Preimage.submask_zero _) with ⟨hq, hV⟩; have hfp0 := (MD4Preimage.thm1_ksBorrow_eq_recBorrow sys.U sys.V).2; have hfp1 := hfp0.trans (MD4Preimage.n39_maj_borrow_subst sys.U sys.V sys.Y sys.c (MD4Preimage.Q15_of sys 0#32 0#32) (MD4Preimage.Q13_of sys 0#32) (MD4Preimage.ksBorrow sys.U sys.V) hq hV).symm; exact ⟨MD4Preimage.Q15_of sys 0#32 0#32, MD4Preimage.Q13_of sys 0#32, hq.trans (MD4Preimage.borrow_fp_imp_sub sys.U (MD4Preimage.MAJ sys.c (MD4Preimage.Q15_of sys 0#32 0#32) sys.Y) (MD4Preimage.ksBorrow sys.U sys.V) hfp1), hV⟩)

/-- Theorem 1.2a (Parameterization Soundness): Every submask pair `u ⊆ F_free, v ⊆ F_br`
produces an exact solution `(Q_15(u,v), Q_13(v))` of system (7). -/
theorem thm1_param_sound (sys : N39Core) (p : SubmaskPair)
    (hok : ksFilterOk sys)
    (hu : isSubmask p.u (F_free sys)) (hv : isSubmask p.v (F_br sys)) :
    n39CoreSolves sys (Q15_of sys p.u p.v) (Q13_of sys p.v) := by (rcases MD4Preimage.n39_param_bitwise_q13_and_maj sys p.u p.v hok hu hv with ⟨hq, hV⟩; have hfp0 := (MD4Preimage.thm1_ksBorrow_eq_recBorrow sys.U sys.V).2; have hfp1 := hfp0.trans (MD4Preimage.n39_maj_borrow_subst sys.U sys.V sys.Y sys.c (MD4Preimage.Q15_of sys p.u p.v) (MD4Preimage.Q13_of sys p.v) (MD4Preimage.ksBorrow sys.U sys.V) hq hV).symm; exact ⟨hq.trans (MD4Preimage.borrow_fp_imp_sub sys.U (MD4Preimage.MAJ sys.c (MD4Preimage.Q15_of sys p.u p.v) sys.Y) (MD4Preimage.ksBorrow sys.U sys.V) hfp1), hV⟩)

/-- Theorem 1.2b (Parameterization Injectivity): Distinct submask pairs `u ⊆ F_free, v ⊆ F_br`
map to distinct solution pairs `(Q_15, Q_13)`. -/
theorem thm1_param_injective (sys : N39Core) (p1 p2 : SubmaskPair)
    (hu1 : isSubmask p1.u (F_free sys)) (hv1 : isSubmask p1.v (F_br sys))
    (hu2 : isSubmask p2.u (F_free sys)) (hv2 : isSubmask p2.v (F_br sys))
    (h15 : Q15_of sys p1.u p1.v = Q15_of sys p2.u p2.v)
    (h13 : Q13_of sys p1.v = Q13_of sys p2.v) :
    p1 = p2 := by (cases p1; cases p2; dsimp at *; have hv := MD4Preimage.n39_param_inj_v sys _ _ hv1 hv2 h13; subst hv; have hu := MD4Preimage.n39_param_inj_u sys _ _ _ hu1 hu2 hv1 h15; subst hu; rfl)

/-- Theorem 1.2c (Parameterization Surjectivity): Every solution `(Q_15, Q_13)` of system (7)
is recovered from its canonical submasks `u = Q_15 &&& F_free` and `v = Q_13 &&& F_br`. -/
theorem thm1_param_surjective (sys : N39Core) (Q15 Q13 : BitVec 32)
    (hsol : n39CoreSolves sys Q15 Q13) :
    isSubmask (Q15 &&& F_free sys) (F_free sys) ∧
    isSubmask (Q13 &&& F_br sys) (F_br sys) ∧
    Q13 = Q13_of sys (Q13 &&& F_br sys) ∧
    Q15 = Q15_of sys (Q15 &&& F_free sys) (Q13 &&& F_br sys) := by
      refine ⟨?_, ?_⟩
      · (rcases MD4Preimage.n39CoreSolves_imp_ks_xor sys Q15 Q13 hsol with ⟨_hq, _hV⟩; exact MD4Preimage.submask_and_self _ _)
      · refine ⟨?_, ?_⟩
        · (rcases MD4Preimage.n39CoreSolves_imp_ks_xor sys Q15 Q13 hsol with ⟨_hq, _hV⟩; exact MD4Preimage.submask_and_self _ _)
        · refine ⟨?_, ?_⟩
          · (rcases MD4Preimage.n39CoreSolves_imp_ks_xor sys Q15 Q13 hsol with ⟨_hq, _hV⟩; exact MD4Preimage.n39_param_surj_q13 sys Q15 Q13 _hq _hV)
          · (rcases MD4Preimage.n39CoreSolves_imp_ks_xor sys Q15 Q13 hsol with ⟨_hq, _hV⟩; exact MD4Preimage.n39_param_surj_q15 sys Q15 Q13 _hq _hV)


theorem n39_r1_0_16 (iv : State) (Mbase : Block) (Q13 Y Q15 : BitVec 32) :
    let w13 := runFwd 0 13 (QWin.ofIV iv) Mbase
    let M13 := phi 13 w13.qm4 w13.qm3 w13.qm2 w13.qm1 Q13
    let M14 := phi 14 w13.qm3 w13.qm2 w13.qm1 Q13 Y
    let M15 := phi 15 w13.qm2 w13.qm1 Q13 Y Q15
    let M := ((Mbase.set ⟨13, by decide⟩ M13).set ⟨14, by decide⟩ M14).set ⟨15, by decide⟩ M15
    runFwd 0 16 (QWin.ofIV iv) M = ⟨w13.qm1, Q13, Y, Q15⟩ := by
      intro w13
      intro M13
      intro M14
      intro M15
      intro M
      (dsimp (config := { zetaDelta := true }) only; change MD4Preimage.runFwd 0 (13 + 3) (MD4Preimage.QWin.ofIV iv) _ = _; rw [MD4Preimage.runFwd_add 0 13 3]; simp only [Nat.reduceAdd]; rw [MD4Preimage.runFwd_congr 0 13 (MD4Preimage.QWin.ofIV iv) _ Mbase (fun j hj => MD4Preimage.set3_other Mbase _ _ _ (MD4Preimage.stepG (0 + j)) _ _ _ (by simpa only [Nat.zero_add] using MD4Preimage.sched_0_13_not_13_15 j hj))]; exact MD4Preimage.runFwd_13_3_phi _ Q13 Y Q15 _ rfl rfl rfl)

theorem n39_r2_16_19 (c Q12 Q13 Y Q15 M0 M4 M8 : BitVec 32) (M : Block)
    (h0 : M ⟨0, by decide⟩ = M0)
    (h4 : M ⟨4, by decide⟩ = M4)
    (h8 : M ⟨8, by decide⟩ = M8)
    (hY : Y = rotr32 c 9 - c - M8 - K2)
    (hsol : n39CoreSolves ⟨rotr32 c 5 - M4 - K2, rotr32 c 3 - Q12 - M0 - K2, Y, c⟩ Q15 Q13) :
    runFwd 16 3 ⟨Q12, Q13, Y, Q15⟩ M = ⟨Q15, c, c, c⟩ := by
      subst h0
      subst h4
      subst h8
      subst hY
      (rcases hsol with ⟨_hs1, _hs2⟩; (try dsimp (config := { zetaDelta := true }) only); (try dsimp only [MD4Preimage.n39CoreSolves] at _hs1 _hs2 ⊢); have _hsp4 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 2 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 4 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 2 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 2 z B = wEnd) (fun _ hz => hz))); have _hsp3 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 1 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 3 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 1 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 1 z B = wEnd) (fun _ hz => hz))); have _hand1 : ∀ x : BitVec 32, (x &&& MD4Preimage.neg1) = x := (fun _ => BitVec.and_allOnes); have _hor1 : (0#32 ||| MD4Preimage.neg1 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hbz3 := MD4Preimage.bv_add_zero_sub2; have _hcol1z : ∀ (r m : BitVec 32), (r + 1#32 - m) - 1#32 + m = r := (fun r m => (MD4Preimage.bv_add_neg1_col3 (r + 1#32 - m) m).symm.trans (MD4Preimage.bv_pad40_col1 r m)); have _hc0 : (0#32 - 1#32 + 1#32 : BitVec 32) = 0#32 := rfl; have _hc1 : (MD4Preimage.neg1 - 1#32 + 2147483649#32 : BitVec 32) = 0x7fffffff#32 := rfl; have _hc2 : (MD4Preimage.neg1 - 1#32 + 1#32 : BitVec 32) = MD4Preimage.neg1 := rfl; (apply (_hsp3 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [_hs2]); (try rw [_hs1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [_hs2]); (try rw [_hs1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try clear _hsp4 _hsp3 _hand1 _hbz3 _hcol1z _hc0 _hc1 _hc2 _Tag _k M); done))

theorem n39_r2_19_23 (c qPrev : BitVec 32) (M : Block)
    (h1 : M ⟨1, by decide⟩ = muR2 3 c)
    (h5 : M ⟨5, by decide⟩ = muR2 5 c)
    (h9 : M ⟨9, by decide⟩ = muR2 9 c) :
    runFwd 19 4 ⟨qPrev, c, c, c⟩ M =
      ⟨rotl32 (qPrev + c + M ⟨12, by decide⟩ + K2) 13, c, c, c⟩ := by ((try dsimp (config := { zetaDelta := true }) only); (try dsimp only [MD4Preimage.muR2, MD4Preimage.n39CoreSolves] at h1 h5 h9 ⊢); have _hsp4 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 2 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 4 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 2 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 2 z B = wEnd) (fun _ hz => hz))); have _hsp3 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 1 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 3 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 1 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 1 z B = wEnd) (fun _ hz => hz))); have _hand1 : ∀ x : BitVec 32, (x &&& MD4Preimage.neg1) = x := (fun _ => BitVec.and_allOnes); have _hor1 : (0#32 ||| MD4Preimage.neg1 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hbz3 := MD4Preimage.bv_add_zero_sub2; have _hcol1z : ∀ (r m : BitVec 32), (r + 1#32 - m) - 1#32 + m = r := (fun r m => (MD4Preimage.bv_add_neg1_col3 (r + 1#32 - m) m).symm.trans (MD4Preimage.bv_pad40_col1 r m)); have _hc0 : (0#32 - 1#32 + 1#32 : BitVec 32) = 0#32 := rfl; have _hc1 : (MD4Preimage.neg1 - 1#32 + 2147483649#32 : BitVec 32) = 0x7fffffff#32 := rfl; have _hc2 : (MD4Preimage.neg1 - 1#32 + 1#32 : BitVec 32) = MD4Preimage.neg1 := rfl; first | (apply (_hsp4 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h1]); (try rw [h5]); (try rw [h9]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h1]); (try rw [h5]); (try rw [h9]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try clear _hsp4 _hsp3 _hand1 _hbz3 _hcol1z _hc0 _hc1 _hc2 _Tag _k M); done) | (apply (_hsp3 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h1]); (try rw [h5]); (try rw [h9]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h1]); (try rw [h5]); (try rw [h9]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try clear _hsp4 _hsp3 _hand1 _hbz3 _hcol1z _hc0 _hc1 _hc2 _Tag _k M); done))

theorem n39_r2_23_27 (c qPrev : BitVec 32) (M : Block)
    (h2  : M ⟨2,  by decide⟩ = muR2 3 c)
    (h6  : M ⟨6,  by decide⟩ = muR2 5 c)
    (h10 : M ⟨10, by decide⟩ = muR2 9 c) :
    runFwd 23 4 ⟨qPrev, c, c, c⟩ M =
      ⟨rotl32 (qPrev + c + M ⟨13, by decide⟩ + K2) 13, c, c, c⟩ := by ((try dsimp (config := { zetaDelta := true }) only); (try dsimp only [MD4Preimage.muR2, MD4Preimage.n39CoreSolves] at h2 h6 h10 ⊢); have _hsp4 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 2 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 4 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 2 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 2 z B = wEnd) (fun _ hz => hz))); have _hsp3 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 1 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 3 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 1 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 1 z B = wEnd) (fun _ hz => hz))); have _hand1 : ∀ x : BitVec 32, (x &&& MD4Preimage.neg1) = x := (fun _ => BitVec.and_allOnes); have _hor1 : (0#32 ||| MD4Preimage.neg1 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hbz3 := MD4Preimage.bv_add_zero_sub2; have _hcol1z : ∀ (r m : BitVec 32), (r + 1#32 - m) - 1#32 + m = r := (fun r m => (MD4Preimage.bv_add_neg1_col3 (r + 1#32 - m) m).symm.trans (MD4Preimage.bv_pad40_col1 r m)); have _hc0 : (0#32 - 1#32 + 1#32 : BitVec 32) = 0#32 := rfl; have _hc1 : (MD4Preimage.neg1 - 1#32 + 2147483649#32 : BitVec 32) = 0x7fffffff#32 := rfl; have _hc2 : (MD4Preimage.neg1 - 1#32 + 1#32 : BitVec 32) = MD4Preimage.neg1 := rfl; first | (apply (_hsp4 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h2]); (try rw [h6]); (try rw [h10]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h2]); (try rw [h6]); (try rw [h10]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try clear _hsp4 _hsp3 _hand1 _hbz3 _hcol1z _hc0 _hc1 _hc2 _Tag _k M); done) | (apply (_hsp3 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h2]); (try rw [h6]); (try rw [h10]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h2]); (try rw [h6]); (try rw [h10]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try clear _hsp4 _hsp3 _hand1 _hbz3 _hcol1z _hc0 _hc1 _hc2 _Tag _k M); done))

theorem n39_r2_27_31 (c qPrev : BitVec 32) (M : Block)
    (h3  : M ⟨3,  by decide⟩ = muR2 3 c)
    (h7  : M ⟨7,  by decide⟩ = muR2 5 c)
    (h11 : M ⟨11, by decide⟩ = muR2 9 c) :
    runFwd 27 4 ⟨qPrev, c, c, c⟩ M =
      ⟨rotl32 (qPrev + c + M ⟨14, by decide⟩ + K2) 13, c, c, c⟩ := by ((try dsimp (config := { zetaDelta := true }) only); (try dsimp only [MD4Preimage.muR2, MD4Preimage.n39CoreSolves] at h3 h7 h11 ⊢); have _hsp4 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 2 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 4 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 2 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 2 z B = wEnd) (fun _ hz => hz))); have _hsp3 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 1 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 3 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 1 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 1 z B = wEnd) (fun _ hz => hz))); have _hand1 : ∀ x : BitVec 32, (x &&& MD4Preimage.neg1) = x := (fun _ => BitVec.and_allOnes); have _hor1 : (0#32 ||| MD4Preimage.neg1 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hbz3 := MD4Preimage.bv_add_zero_sub2; have _hcol1z : ∀ (r m : BitVec 32), (r + 1#32 - m) - 1#32 + m = r := (fun r m => (MD4Preimage.bv_add_neg1_col3 (r + 1#32 - m) m).symm.trans (MD4Preimage.bv_pad40_col1 r m)); have _hc0 : (0#32 - 1#32 + 1#32 : BitVec 32) = 0#32 := rfl; have _hc1 : (MD4Preimage.neg1 - 1#32 + 2147483649#32 : BitVec 32) = 0x7fffffff#32 := rfl; have _hc2 : (MD4Preimage.neg1 - 1#32 + 1#32 : BitVec 32) = MD4Preimage.neg1 := rfl; first | (apply (_hsp4 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h3]); (try rw [h7]); (try rw [h11]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h3]); (try rw [h7]); (try rw [h11]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try clear _hsp4 _hsp3 _hand1 _hbz3 _hcol1z _hc0 _hc1 _hc2 _Tag _k M); done) | (apply (_hsp3 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h3]); (try rw [h7]); (try rw [h11]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h3]); (try rw [h7]); (try rw [h11]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hor1, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try clear _hsp4 _hsp3 _hand1 _hbz3 _hcol1z _hc0 _hc1 _hc2 _Tag _k M); done))

theorem n39_r3_32_36 (c Q31 Q32 Q33 Q34 Q35 : BitVec 32) (M : Block)
    (h0  : M ⟨0,  by decide⟩ = rotr32 Q32 3  - c - Q31 - K3)
    (h8  : M ⟨8,  by decide⟩ = rotr32 Q33 9  - c - XOR3 Q32 Q31 c - K3)
    (h4  : M ⟨4,  by decide⟩ = rotr32 Q34 11 - c - XOR3 Q33 Q32 Q31 - K3)
    (h12 : M ⟨12, by decide⟩ = rotr32 Q35 15 - XOR3 Q34 Q33 Q32 - Q31 - K3) :
    runFwd 32 4 ⟨c, c, c, Q31⟩ M = ⟨Q32, Q33, Q34, Q35⟩ := by ((try dsimp (config := { zetaDelta := true }) only); (try dsimp only at h0 h8 h4 h12 ⊢); have _hsp4 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 2 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 4 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 2 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 2 z B = wEnd) (fun _ hz => hz))); have _hsp3 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 1 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 3 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 1 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 1 z B = wEnd) (fun _ hz => hz))); have _hand1 : ∀ x : BitVec 32, (x &&& MD4Preimage.neg1) = x := (fun _ => BitVec.and_allOnes); have _hand2 : ∀ x : BitVec 32, (MD4Preimage.neg1 &&& x) = x := (fun _ => BitVec.allOnes_and); have _hor1 : (0#32 ||| MD4Preimage.neg1 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hor2 : (MD4Preimage.neg1 ||| 0#32 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hbz3 := MD4Preimage.bv_add_zero_sub2; have _hcol1z : ∀ (r m : BitVec 32), (r + 1#32 - m) - 1#32 + m = r := (fun r m => (MD4Preimage.bv_add_neg1_col3 (r + 1#32 - m) m).symm.trans (MD4Preimage.bv_pad40_col1 r m)); have _hc0 : (0#32 - 1#32 + 1#32 : BitVec 32) = 0#32 := rfl; have _hc1 : (MD4Preimage.neg1 - 1#32 + 2147483649#32 : BitVec 32) = 0x7fffffff#32 := rfl; have _hc2 : (MD4Preimage.neg1 - 1#32 + 1#32 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hc3 : (MD4Preimage.neg1 + 1#32 : BitVec 32) = 0#32 := rfl; have _hc440 : (MD4Preimage.neg1 + 440#32 : BitVec 32) = 439#32 := rfl; have _hc952 : (MD4Preimage.neg1 + 952#32 : BitVec 32) = 951#32 := rfl; (apply (_hsp4 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h0]); (try rw [h8]); (try rw [h4]); (try rw [h12]); (try simp only [_hand1, _hand2, _hor1, _hor2, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hand2, _hor1, _hor2, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try rfl); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h0]); (try rw [h8]); (try rw [h4]); (try rw [h12]); (try simp only [_hand1, _hand2, _hor1, _hor2, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hand2, _hor1, _hor2, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try rfl); done))

theorem n39_r3_36_39 (c Q32 Q33 Q34 Q35 Q36 Q37 Q38 : BitVec 32) (M : Block)
    (h2  : M ⟨2,  by decide⟩ = muR2 3 c)
    (h10 : M ⟨10, by decide⟩ = muR2 9 c)
    (h6  : M ⟨6,  by decide⟩ = muR2 5 c)
    (hq32 : Q32 = rotr32 Q36 3  - XOR3 Q35 Q34 Q33 - muR2 3 c - K3)
    (hq33 : Q33 = rotr32 Q37 9  - XOR3 Q36 Q35 Q34 - muR2 9 c - K3)
    (hq34 : Q34 = rotr32 Q38 11 - XOR3 Q37 Q36 Q35 - muR2 5 c - K3) :
    runFwd 36 3 ⟨Q32, Q33, Q34, Q35⟩ M = ⟨Q35, Q36, Q37, Q38⟩ := by
      subst hq32
      subst hq33
      subst hq34
      ((try dsimp (config := { zetaDelta := true }) only); (try dsimp only [MD4Preimage.muR2] at h2 h10 h6 ⊢); have _hsp4 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 2 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 4 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 2 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 2 z B = wEnd) (fun _ hz => hz))); have _hsp3 : ∀ (s : Nat) (w wEnd : MD4Preimage.QWin) (B : MD4Preimage.Block), (∀ (Tag : MD4Preimage.QWin → Prop), (∀ (wMid : MD4Preimage.QWin), MD4Preimage.runFwd (s + 2) 1 wMid B = wEnd → Tag wMid) → Tag (MD4Preimage.runFwd s 2 w B)) → MD4Preimage.runFwd s 3 w B = wEnd := (fun s w wEnd B h1 => (MD4Preimage.runFwd_add s 2 1 w B).trans (h1 (fun z => MD4Preimage.runFwd (s + 2) 1 z B = wEnd) (fun _ hz => hz))); have _hand1 : ∀ x : BitVec 32, (x &&& MD4Preimage.neg1) = x := (fun _ => BitVec.and_allOnes); have _hand2 : ∀ x : BitVec 32, (MD4Preimage.neg1 &&& x) = x := (fun _ => BitVec.allOnes_and); have _hor1 : (0#32 ||| MD4Preimage.neg1 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hor2 : (MD4Preimage.neg1 ||| 0#32 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hbz3 := MD4Preimage.bv_add_zero_sub2; have _hcol1z : ∀ (r m : BitVec 32), (r + 1#32 - m) - 1#32 + m = r := (fun r m => (MD4Preimage.bv_add_neg1_col3 (r + 1#32 - m) m).symm.trans (MD4Preimage.bv_pad40_col1 r m)); have _hc0 : (0#32 - 1#32 + 1#32 : BitVec 32) = 0#32 := rfl; have _hc1 : (MD4Preimage.neg1 - 1#32 + 2147483649#32 : BitVec 32) = 0x7fffffff#32 := rfl; have _hc2 : (MD4Preimage.neg1 - 1#32 + 1#32 : BitVec 32) = MD4Preimage.neg1 := rfl; have _hc3 : (MD4Preimage.neg1 + 1#32 : BitVec 32) = 0#32 := rfl; have _hc440 : (MD4Preimage.neg1 + 440#32 : BitVec 32) = 439#32 := rfl; have _hc952 : (MD4Preimage.neg1 + 952#32 : BitVec 32) = 951#32 := rfl; (apply (_hsp3 _ _ _ _); intro _Tag _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h2]); (try rw [h10]); (try rw [h6]); (try simp only [_hand1, _hand2, _hor1, _hor2, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hand2, _hor1, _hor2, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try rfl); apply _k; (try simp only [Nat.reduceAdd]); (try dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepQ, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, MD4Preimage.stepFn, MD4Preimage.stepK, MD4Preimage.stepS, MD4Preimage.QWin.ofIV, MD4Preimage.Block.set, List.getD, Option.getD]); (try simp only [Fin.ext_iff, Fin.val_ofNat, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, eq_self, ↓reduceIte]); (try dsimp only [MD4Preimage.muR2]); (try rw [h2]); (try rw [h10]); (try rw [h6]); (try simp only [_hand1, _hand2, _hor1, _hor2, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [_hand1, _hand2, _hor1, _hor2, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, MD4Preimage.IF_zero, MD4Preimage.IF_neg1, MD4Preimage.IF_eq_yz, MD4Preimage.IF_eq_xy, MD4Preimage.IF_neg1_zero, MD4Preimage.IF_zero_right, MD4Preimage.MAJ_cc, MD4Preimage.MAJ_cbc, MD4Preimage.MAJ_ucc, MD4Preimage.XOR3_ucc, MD4Preimage.bv_pad40_col1, MD4Preimage.bv_pad40_step13, MD4Preimage.bv_c_n1_0_1, MD4Preimage.bv_c_0_0_n1, MD4Preimage.bv_c_0_n1_1, MD4Preimage.bv_c_n1_n1_1, MD4Preimage.bv_c_n1_0_0, MD4Preimage.bv_c_pad40_14, MD4Preimage.bv_c_pad45_13, MD4Preimage.bv_c_pad45_14, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_col3, MD4Preimage.bv_add_n1_0_r1, MD4Preimage.bv_add_r_sub2, MD4Preimage.bv_add_b_0_n1_sub, MD4Preimage.bv_n39_s16, MD4Preimage.bv_n39_s17, MD4Preimage.bv_n39_s35, MD4Preimage.bv_step_add_phi, MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [BitVec.add_zero, BitVec.zero_add, _hbz3, _hcol1z, _hc0, _hc1, _hc2, _hc3, _hc440, _hc952, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.IF_zero_right, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try simp only [eq_self, MD4Preimage.IF_eq_yz, MD4Preimage.IF_zero, MD4Preimage.bv_add_zero_sub2, MD4Preimage.bv_add_neg1_sub2, MD4Preimage.rotl32_zero, MD4Preimage.rotl32_neg1]); (try rfl); done))

theorem n39_step31_iff (c Q27 M15 Q31 : BitVec 32) (M : Block)
    (h15 : M ⟨15, by decide⟩ = M15) :
    stepFwd 31 ⟨Q27, c, c, c⟩ M = ⟨c, c, c, Q31⟩ ↔
      Q27 + M15 = rotr32 Q31 13 - c - K2 := by
        constructor
        · intro h
          subst h15
          (first | (have _h4 := congrArg MD4Preimage.QWin.qm1 h; dsimp (config := { zetaDelta := true }) [MD4Preimage.stepFwd, MD4Preimage.stepG, MD4Preimage.stepGIdx] at _h4; rw [MD4Preimage.stepQ_eq_iff_phi] at _h4; dsimp [MD4Preimage.phi, MD4Preimage.stepFn, MD4Preimage.stepS, MD4Preimage.stepK, MD4Preimage.neg1] at _h4 ⊢; try rw [MD4Preimage.MAJ_cc] at _h4; try rw [MD4Preimage.IF_neg1_zero] at _h4; bv_omega) | (dsimp (config := { zetaDelta := true }) [MD4Preimage.stepFwd, MD4Preimage.stepG, MD4Preimage.stepGIdx]; congr 1; rw [MD4Preimage.stepQ_eq_iff_phi]; dsimp [MD4Preimage.phi, MD4Preimage.stepFn, MD4Preimage.stepS, MD4Preimage.stepK, MD4Preimage.neg1] at *; try rw [MD4Preimage.MAJ_cc]; try rw [MD4Preimage.IF_neg1_zero]; have := h; bv_omega))
          grind
        · intro h
          subst h15
          (first | (have _h4 := congrArg MD4Preimage.QWin.qm1 h; dsimp (config := { zetaDelta := true }) [MD4Preimage.stepFwd, MD4Preimage.stepG, MD4Preimage.stepGIdx] at _h4; rw [MD4Preimage.stepQ_eq_iff_phi] at _h4; dsimp [MD4Preimage.phi, MD4Preimage.stepFn, MD4Preimage.stepS, MD4Preimage.stepK, MD4Preimage.neg1] at _h4 ⊢; try rw [MD4Preimage.MAJ_cc] at _h4; try rw [MD4Preimage.IF_neg1_zero] at _h4; bv_omega) | (dsimp (config := { zetaDelta := true }) [MD4Preimage.stepFwd, MD4Preimage.stepG, MD4Preimage.stepGIdx]; congr 1; rw [MD4Preimage.stepQ_eq_iff_phi]; dsimp [MD4Preimage.phi, MD4Preimage.stepFn, MD4Preimage.stepS, MD4Preimage.stepK, MD4Preimage.neg1] at *; try rw [MD4Preimage.MAJ_cc]; try rw [MD4Preimage.IF_neg1_zero]; have := h; bv_omega))
          grind

theorem buildN39_traces (dm : Bool) (iv T : State) (cand : N39Cand)
    (hok : ksFilterOk (buildN39 dm iv T cand).1)
    (hu : isSubmask cand.u (F_free (buildN39 dm iv T cand).1))
    (hv : isSubmask cand.v (F_br (buildN39 dm iv T cand).1)) :
    runFwd 0 31 (QWin.ofIV iv) (buildN39 dm iv T cand).2.1 =
      ⟨(buildN39 dm iv T cand).2.2.1, cand.c, cand.c, cand.c⟩ ∧
    runFwd 32 7 ⟨cand.c, cand.c, cand.c, cand.Q31⟩ (buildN39 dm iv T cand).2.1 =
      termWin dm 39 iv T := by
        refine ⟨?_, ?_⟩
        · (have _hsol := MD4Preimage.thm1_param_sound (MD4Preimage.buildN39 dm iv T cand).1 ⟨cand.u, cand.v⟩ hok hu hv; dsimp (config := { zeta := false }) only [MD4Preimage.buildN39] at _hsol ⊢; (try dsimp only at _hsol ⊢); change MD4Preimage.runFwd 0 (16 + 3 + 4 + 4 + 4) (MD4Preimage.QWin.ofIV iv) _ = _; rw [MD4Preimage.runFwd_add 0 (16 + 3 + 4 + 4) 4, MD4Preimage.runFwd_add 0 (16 + 3 + 4) 4, MD4Preimage.runFwd_add 0 (16 + 3) 4, MD4Preimage.runFwd_add 0 16 3]; simp only [Nat.reduceAdd]; rw [MD4Preimage.n39_r1_0_16, MD4Preimage.n39_r2_16_19 cand.c _ _ _ _ _ _ _ _ (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) rfl _hsol, MD4Preimage.n39_r2_19_23 cand.c _ _ (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl), MD4Preimage.n39_r2_23_27 cand.c _ _ (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl), MD4Preimage.n39_r2_27_31 cand.c _ _ (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl)]; rw [MD4Preimage.set3_other _ _ _ _ ⟨12, by decide⟩ _ _ _ (by decide)]; rw [MD4Preimage.Block.set_other _ ⟨15, by decide⟩ ⟨13, by decide⟩ _ (by decide), MD4Preimage.Block.set_other _ ⟨14, by decide⟩ ⟨13, by decide⟩ _ (by decide), MD4Preimage.Block.set_same]; rw [MD4Preimage.Block.set_other _ ⟨15, by decide⟩ ⟨14, by decide⟩ _ (by decide), MD4Preimage.Block.set_same]; (try rfl); done)
        · (dsimp (config := { zeta := false }) only [MD4Preimage.buildN39]; (try dsimp only); change MD4Preimage.runFwd 32 (4 + 3) _ _ = _; rw [MD4Preimage.runFwd_add 32 4 3]; simp only [Nat.reduceAdd]; rw [MD4Preimage.n39_r3_32_36 cand.c cand.Q31 _ _ _ _ _ (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl), MD4Preimage.n39_r3_36_39 cand.c _ _ _ _ _ _ _ _ (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) (by rw [MD4Preimage.set3_other _ _ _ _ _ _ _ _ (by decide)]; rfl) rfl rfl rfl]; (try rfl); done)

/-- Theorem 1.2d (39-Step Subspace Closure): Whenever filter (8) holds and `(u, v)` are valid
submasks, the reconstructed block `M` is an exact 39-step preimage of `T` iff closing equation (9) holds. -/
theorem thm1_n39_closure_iff (dm : Bool) (iv T : State) (cand : N39Cand)
    (hok : ksFilterOk (buildN39 dm iv T cand).1)
    (hu : isSubmask cand.u (F_free (buildN39 dm iv T cand).1))
    (hv : isSubmask cand.v (F_br (buildN39 dm iv T cand).1)) :
    let (_, M, Q27, M15) := buildN39 dm iv T cand
    md4Compress 39 dm iv M = T ↔ Q27 + M15 = rotr32 cand.Q31 13 - cand.c - K2 := by (rcases MD4Preimage.buildN39_traces dm iv T cand hok hu hv with ⟨_ht1, _ht2⟩; have _hm15 : (MD4Preimage.buildN39 dm iv T cand).2.1 ⟨15, by decide⟩ = (MD4Preimage.buildN39 dm iv T cand).2.2.2 := (by dsimp only [MD4Preimage.buildN39]; exact MD4Preimage.Block.set_same _ _ _); change MD4Preimage.md4Compress 39 dm iv (MD4Preimage.buildN39 dm iv T cand).2.1 = T ↔ (MD4Preimage.buildN39 dm iv T cand).2.2.1 + (MD4Preimage.buildN39 dm iv T cand).2.2.2 = MD4Preimage.rotr32 cand.Q31 13 - cand.c - MD4Preimage.K2; rw [MD4Preimage.md4Compress_eq_iff]; change MD4Preimage.runFwd 0 (32 + 7) (MD4Preimage.QWin.ofIV iv) _ = _ ↔ _; rw [MD4Preimage.runFwd_add 0 32 7]; simp only [Nat.reduceAdd]; rw [← _ht2, MD4Preimage.runFwd_inj 32 7]; change MD4Preimage.stepFwd 31 (MD4Preimage.runFwd 0 31 (MD4Preimage.QWin.ofIV iv) _) _ = _ ↔ _; rw [_ht1]; exact MD4Preimage.n39_step31_iff cand.c _ _ cand.Q31 _ _hm15)

end MD4Preimage
