-- SPDX-License-Identifier: MIT
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic model of the GGUF runtime and routed LoRA kernels.
Weights and accumulators denote exact rationals. Signed overflow below is
a two's-complement machine model, not a guarantee of C++ semantics. -/
namespace TundraAudit.LoRA

def kMoePromptChunk : ℤ := 2048
def kLoraChunkTok : ℕ := 64
def moe_rows (top : ℤ) := kMoePromptChunk * max 1 top

/-- Dimension checks for a prepared, active bank with matching dimensions.
The prompt path requires nonzero top-k, even though init accepts zero. -/
def admitted (top rows ff : ℤ) : Prop :=
  1 ≤ top ∧ top ≤ 64 ∧ 1 ≤ rows ∧ rows ≤ moe_rows top ∧ 0 < ff ∧ 32 ∣ ff

def wrap32 (z : ℤ) := ((z + 2^31) % 2^32) - 2^31
def tdiv (a b : ℤ) := Int.tdiv a b
def end32 (rows ff : ℤ) := wrap32 (rows * ff)
def blocks32 (rows ff : ℤ) := tdiv (wrap32 (end32 rows ff + 255)) 256
def grid32 (rows ff : ℤ) := min (blocks32 rows ff) 1024
def uint32 (z : ℤ) := z % 2^32
def total64 (rows ff : ℤ) := rows * ff
def blocks64 (rows ff : ℤ) := (total64 rows ff + 255) / 256
def grid64 (rows ff : ℤ) := min (blocks64 rows ff) 1024

lemma top64_end_negative : end32 131072 16384 < 0 := by apply Int.neg_of_neg_pos; solve_by_elim (maxDepth := 3)
lemma top64_grid_negative : grid32 131072 16384 < 0 := by apply Int.neg_of_neg_pos; solve_by_elim (maxDepth := 3)
lemma top64_grid_large : 2^31 - 1 < uint32 (grid32 131072 16384) := by apply Int.sub_one_lt_of_le; solve_by_elim (maxDepth := 3)

lemma top64_admitted : admitted 64 131072 16384 := by
  simp_all [TundraAudit.LoRA.admitted]
  rfl

theorem routed_activation_overflow_top64_ff16384 :
    admitted 64 131072 16384 ∧ 131072 * (16384 : ℤ) = 2^31 ∧
    blocks64 131072 16384 = 8388608 ∧ grid64 131072 16384 = 1024 ∧
    end32 131072 16384 = -2147483648 ∧ end32 131072 16384 < 0 ∧
    blocks32 131072 16384 = -8388607 ∧ grid32 131072 16384 = -8388607 ∧
    grid32 131072 16384 < 0 ∧ uint32 (grid32 131072 16384) = 4286578689 ∧
    2^31 - 1 < uint32 (grid32 131072 16384) := by
      refine ⟨?_, ?_⟩
      · exact TundraAudit.LoRA.top64_admitted
      · refine ⟨?_, ?_⟩
        · simp
        · refine ⟨?_, ?_⟩
          · aesop (add safe TundraAudit.LoRA.top64_admitted)
          · refine ⟨?_, ?_⟩
            · aesop (add safe TundraAudit.LoRA.top64_admitted)
            · refine ⟨?_, ?_⟩
              · aesop (add safe TundraAudit.LoRA.top64_admitted)
              · refine ⟨?_, ?_⟩
                · exact TundraAudit.LoRA.top64_end_negative
                · refine ⟨?_, ?_⟩
                  · aesop (add safe TundraAudit.LoRA.top64_admitted)
                  · refine ⟨?_, ?_⟩
                    · aesop (add safe TundraAudit.LoRA.top64_admitted)
                    · refine ⟨?_, ?_⟩
                      · exact TundraAudit.LoRA.top64_grid_negative
                      · refine ⟨?_, ?_⟩
                        · aesop (add safe TundraAudit.LoRA.top64_admitted)
                        · exact TundraAudit.LoRA.top64_grid_large

theorem routed_activation_overflow_glimmer_ff19968 :
    admitted 64 107550 19968 ∧ total64 107550 19968 = 2147558400 ∧
    2^31 - 1 < total64 107550 19968 ∧ blocks64 107550 19968 = 8388900 ∧
    grid64 107550 19968 = 1024 ∧ end32 107550 19968 = -2147408896 ∧
    end32 107550 19968 < 0 ∧ blocks32 107550 19968 = -8388315 ∧
    grid32 107550 19968 = -8388315 ∧ grid32 107550 19968 < 0 ∧
    uint32 (grid32 107550 19968) = 4286578981 ∧
    2^31 - 1 < uint32 (grid32 107550 19968) := by
      refine ⟨?_, ?_⟩
      · unfold TundraAudit.LoRA.admitted at *
        refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · omega
            · refine ⟨?_, ?_⟩
              · rw [← _root_.sub_nonneg]; solve_by_elim (maxDepth := 3)
              · refine ⟨?_, ?_⟩
                · omega
                · omega
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · apply Int.sub_one_lt_of_le; solve_by_elim (maxDepth := 3)
          · refine ⟨?_, ?_⟩
            · rfl
            · refine ⟨?_, ?_⟩
              · rfl
              · refine ⟨?_, ?_⟩
                · rfl
                · refine ⟨?_, ?_⟩
                  · apply Int.neg_of_neg_pos; solve_by_elim (maxDepth := 3)
                  · refine ⟨?_, ?_⟩
                    · rfl
                    · refine ⟨?_, ?_⟩
                      · rfl
                      · refine ⟨?_, ?_⟩
                        · apply Int.neg_of_neg_pos; solve_by_elim (maxDepth := 3)
                        · refine ⟨?_, ?_⟩
                          · rfl
                          · apply Int.sub_one_lt_of_le; solve_by_elim (maxDepth := 3)

/-- Standalone arithmetic boundary outside the current prompt capacity. -/
theorem routed_activation_add255_boundary_overflow :
    moe_rows 64 < 67108863 ∧ total64 67108863 32 = 2147483616 ∧
    total64 67108863 32 ≤ 2^31 - 1 ∧ end32 67108863 32 = 2147483616 ∧
    wrap32 (end32 67108863 32 + 255) = -2147483425 ∧
    blocks32 67108863 32 = -8388607 ∧ grid32 67108863 32 < 0 := by
      refine ⟨?_, ?_⟩
      · rw [← _root_.sub_neg]; solve_by_elim (maxDepth := 3)
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · apply Int.le_sub_one_of_lt; solve_by_elim (maxDepth := 3)
          · refine ⟨?_, ?_⟩
            · rfl
            · refine ⟨?_, ?_⟩
              · rfl
              · refine ⟨?_, ?_⟩
                · rfl
                · apply Int.neg_of_neg_pos; solve_by_elim (maxDepth := 3)

theorem negative_end_skips (i rows ff : ℤ) (hi : 0 ≤ i) (h : end32 rows ff < 0) :
    ¬ i < end32 rows ff := by
      intro h1
      omega

lemma product_bound (rows ff : ℤ) (hr : 1 ≤ rows) (hr' : rows ≤ 131072)
    (hf : 1 ≤ ff) (hf' : ff ≤ 2^30) :
    1 ≤ rows * ff ∧ rows * ff ≤ 131072 * 2^30 := by
      refine ⟨?_, ?_⟩
      · nlinarith
      · apply mul_le_mul <;> [assumption; assumption; positivity; positivity]

lemma grid_bound (n : ℤ) (hn : 1 ≤ n) :
    1 ≤ min ((n + 255) / 256) 1024 ∧ min ((n + 255) / 256) 1024 ≤ 1024 := by
      refine ⟨?_, ?_⟩
      · omega
      · omega

lemma int64_count_pos (rows ff : ℤ) (hr : 1 ≤ rows) (hf : 1 ≤ ff) :
    1 ≤ rows * ff := by exact le_trans (le_of_le_of_eq hf (show ff = 1 * ff from by ring)) (mul_le_mul_of_nonneg_right hr (by positivity))

lemma int64_count_safe (rows ff : ℤ) (hr : 1 ≤ rows) (hr' : rows ≤ 131072)
    (_hf : 1 ≤ ff) (hf' : ff ≤ 2^30) : rows * ff + 255 < 2^63 := by nlinarith

lemma positive_grid (n : ℤ) (hn : 1 ≤ n) : 1 ≤ min ((n + 255) / 256) 1024 := by omega

attribute [local grind! .] int64_count_pos

lemma launch_nonempty (rows ff : ℤ) (hr : 1 ≤ rows) (hf : 1 ≤ ff) :
    1 ≤ min ((rows * ff + 255) / 256) 1024 := by exact TundraAudit.LoRA.positive_grid (rows * ff) (TundraAudit.LoRA.int64_count_pos rows ff hr hf)

attribute [local grind! .] launch_nonempty

theorem routed_activation_int64_fix_sound (rows ff : ℤ) (hr : 1 ≤ rows)
    (hr' : rows ≤ 131072) (hf : 1 ≤ ff) (hf' : ff ≤ 2^30) :
    1 ≤ rows * ff ∧ rows * ff + 255 < 2^63 ∧
    1 ≤ min ((rows * ff + 255) / 256) 1024 ∧ min ((rows * ff + 255) / 256) 1024 ≤ 1024 := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.LoRA.int64_count_pos <;> assumption
      · refine ⟨?_, ?_⟩
        · apply TundraAudit.LoRA.int64_count_safe <;> assumption
        · refine ⟨?_, ?_⟩
          · apply TundraAudit.LoRA.launch_nonempty <;> assumption
          · omega

def align16 (n : ℕ) : ℕ := ((n + 15) / 16) * 16

theorem align16_dvd (n : ℕ) : 16 ∣ align16 n := by simp_all [TundraAudit.LoRA.align16]
theorem align16_ge (n : ℕ) : n ≤ align16 n := by grind [TundraAudit.LoRA.align16]
theorem align16_le (n : ℕ) : align16 n ≤ n + 15 := by grind [TundraAudit.LoRA.align16]
theorem align16_idem (n : ℕ) : align16 (align16 n) = align16 n := by grind [TundraAudit.LoRA.align16]
theorem align16_mono (a b : ℕ) (h : a ≤ b) : align16 a ≤ align16 b := by grind [TundraAudit.LoRA.align16]

theorem scratch_bound (rank : ℕ) (h : rank ≤ 256) :
    2 * 64 * rank * 4 ≤ 131072 := by
      have key0 : rank ≤ (256 : ℕ) := le_of_eq_of_le (by ring1) (le_of_le_of_eq h (by ring1))
      have goal' : (512 : ℕ) * rank ≤ (131072 : ℕ) := by linarith only [key0, show (0 : ℕ) ≤ rank by positivity]
      exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

/- For a grouped launch, the relative index is i - start[0]*ff.
The thread number is flattened as blockIdx.x * 256 + threadIdx.x.
The quotient gives its loop iteration, the remainder gives the thread. -/

theorem grid_stride_divmod_iff (d s q lane : ℤ) (hs : 0 < s) :
    d / s = q ∧ d % s = lane ↔ lane + s * q = d ∧ 0 ≤ lane ∧ lane < s := by exact Int.ediv_emod_unique ‹_›

theorem grid_stride_visit (d s : ℤ) (hd : 0 ≤ d) (hs : 0 < s) :
    0 ≤ d / s ∧ 0 ≤ d % s ∧ d % s < s ∧ d % s + s * (d / s) = d := by
      refine ⟨?_, ?_⟩
      · positivity
      · refine ⟨?_, ?_⟩
        · aesop (add safe Int.emod_nonneg)
        · refine ⟨?_, ?_⟩
          · apply Int.emod_lt_of_pos; assumption
          · apply Int.emod_add_mul_ediv

theorem grid_stride_exactly_once (lo hi i s q lane : ℤ)
    (_hi₁ : lo ≤ i) (_hi₂ : i < hi) (hs : 0 < s) :
    (i - lo) / s = q ∧ (i - lo) % s = lane ↔
      lane + s * q = i - lo ∧ 0 ≤ lane ∧ lane < s := by apply TundraAudit.LoRA.grid_stride_divmod_iff; assumption

theorem thread_coordinates (lane grid : ℤ) (hl : 0 ≤ lane) (hu : lane < 256 * grid) :
    0 ≤ lane / 256 ∧ lane / 256 < grid ∧ 0 ≤ lane % 256 ∧ lane % 256 < 256 ∧
    lane / 256 * 256 + lane % 256 = lane := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · omega
          · refine ⟨?_, ?_⟩
            · omega
            · omega

theorem stride_positive (grid : ℤ) (h : 1 ≤ grid) (h' : grid ≤ 1024) :
    0 < 256 * grid ∧ 256 * grid ≤ 262144 := by
      refine ⟨?_, ?_⟩
      · omega
      · omega

theorem start_end_bound (first last rows ff : ℤ)
    (h₀ : 0 ≤ first) (h₁ : first ≤ last) (h₂ : last ≤ rows) (hf : 1 ≤ ff) :
    0 ≤ first * ff ∧ first * ff ≤ last * ff ∧ last * ff ≤ rows * ff := by
      refine ⟨?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_right hf h₀]
      · refine ⟨?_, ?_⟩
        · nlinarith [mul_le_mul_of_nonneg_right hf h₀]
        · nlinarith [mul_le_mul_of_nonneg_right hf h₀]

theorem loop_increment_bound (i n grid : ℤ) (h : i < n) (hn : n ≤ 131072 * 2^30)
    (hg : grid ≤ 1024) : i + 256 * grid < 2^63 := by omega

/- Cursor arithmetic. Map length is zero on the dense path. -/
def a_off (cursor : ℕ) := align16 cursor
def b_off (cursor sa m : ℕ) := align16 (a_off cursor + sa * m)
def map_off (cursor sa sb m : ℕ) := align16 (b_off cursor sa m + sb * m)
def map_bytes (m E : ℕ) := if m < E then 4 * E else 0
def slab_bytes (cursor sa sb m E : ℕ) :=
  map_off cursor sa sb m + align16 (map_bytes m E)

theorem slab_alignment (c sa sb m : ℕ) :
    16 ∣ a_off c ∧ 16 ∣ b_off c sa m ∧ 16 ∣ map_off c sa sb m := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.LoRA.align16_dvd
      · refine ⟨?_, ?_⟩
        · apply TundraAudit.LoRA.align16_dvd
        · apply TundraAudit.LoRA.align16_dvd

theorem slab_nonoverlap (c sa sb m E : ℕ) :
    a_off c + sa*m ≤ b_off c sa m ∧ b_off c sa m + sb*m ≤ map_off c sa sb m ∧
    map_off c sa sb m + map_bytes m E ≤ slab_bytes c sa sb m E := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.LoRA.align16_ge
      · refine ⟨?_, ?_⟩
        · apply TundraAudit.LoRA.align16_ge
        · have := @TundraAudit.LoRA.align16_ge
          (simp only [TundraAudit.LoRA.map_off, TundraAudit.LoRA.map_bytes, TundraAudit.LoRA.slab_bytes] at *; have hc0 := this c; have hc1 := this sa; have hc2 := this sb; have hc3 := this m; have hc4 := this E; have hc5 := this (TundraAudit.LoRA.map_off c sa sb m); have hc6 := this (TundraAudit.LoRA.map_bytes m E); have hc7 := this (TundraAudit.LoRA.map_off c sa sb m + TundraAudit.LoRA.map_bytes m E); have hc8 := this (TundraAudit.LoRA.slab_bytes c sa sb m E); grind)

theorem disjoint_intervals (a b p sa sb sp size : ℕ)
    (hab : a + sa ≤ b) (hbp : b + sb ≤ p) (hps : p + sp ≤ size)
    (x y z : ℕ) (hx : x < sa) (hy : y < sb) (hz : z < sp) :
    a + x < b + y ∧ b + y < p + z ∧ p + z < size := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · omega

theorem align16_append (c n : ℕ) : (((c + 15) / 16 * 16 + n + 15) / 16) * 16 = (c + 15) / 16 * 16 + (n + 15) / 16 * 16 := by omega

theorem chunk_cover (i n : ℕ) (hi : i < n) :
    i / 64 * 64 + i % 64 = i ∧ i % 64 < min 64 (n - i / 64 * 64) := by
      refine ⟨?_, ?_⟩
      · omega
      · omega

theorem chunk_coordinates (q j i : ℕ) (hj : j < 64) (h : q * 64 + j = i) :
    q = i / 64 ∧ j = i % 64 := by
      refine ⟨?_, ?_⟩
      · subst h
        omega
      · subst h
        omega

theorem tiling_invariance (f : ℕ → ℚ) (i : ℕ) :
    f (i / 64 * 64 + i % 64) = f i := by grind (splits := 4) (ematch := 3)

/- Matrix slices are decoded weights. Expert ids below are in bounds.
Fin E corresponds to the successful bounds checks in moe_slice. -/
def effective_scale (alpha user_scale : ℚ) (rank : ℕ) : ℚ :=
  (alpha / rank) * user_scale

def pair_scale (alpha alpha_override user_scale : ℚ) (rank : ℕ) :=
  effective_scale (if alpha_override = 0 then alpha else alpha_override) user_scale rank

theorem pair_default (a u : ℚ) (r : ℕ) : pair_scale a 0 u r = effective_scale a u r := by rfl
theorem pair_override (a b u : ℚ) (r : ℕ) (h : b ≠ 0) :
    pair_scale a b u r = (b / r) * u := by
      simp [TundraAudit.LoRA.pair_scale]
      grind [TundraAudit.LoRA.effective_scale]
theorem zero_user (a : ℚ) (r : ℕ) : effective_scale a 0 r = 0 := by simp_all [TundraAudit.LoRA.effective_scale]
theorem zero_rank (a u : ℚ) : effective_scale a u 0 = 0 := by simp_all [TundraAudit.LoRA.effective_scale]

variable {E R I O : ℕ}
abbrev Matrix (m n : ℕ) := Fin m → Fin n → ℚ

def delta (A : Matrix R I) (B : Matrix O R) (x : Fin I → ℚ) (o : Fin O) : ℚ :=
  ∑ k : Fin R, B o k * (∑ j : Fin I, A k j * x j)

theorem delta_zero_A (B : Matrix O R) (x : Fin I → ℚ) (o : Fin O) :
    delta 0 B x o = 0 := by simp (disch := first | assumption | fun_prop | positivity | solve_by_elim (maxDepth := 3)) [TundraAudit.LoRA.delta]
theorem delta_zero_B (A : Matrix R I) (x : Fin I → ℚ) (o : Fin O) :
    delta (O := O) A 0 x o = 0 := by simp (disch := first | assumption | fun_prop | positivity | solve_by_elim (maxDepth := 3)) [TundraAudit.LoRA.delta]

variable (A : Fin E → Matrix R I) (B : Fin E → Matrix O R)
open scoped Classical

@[simp] noncomputable def lora_active_slices :=
  (List.finRange E).filter fun e => decide (A e ≠ 0 ∧ B e ≠ 0)

lemma filter_fin (p : Fin E → Bool) (e : Fin E) :
    e ∈ (List.finRange E).filter p ↔ p e = true := by
      constructor
      · intro h
        grind (splits := 4) (ematch := 3)
      · intro h
        exact List.mem_filter_of_mem (List.mem_finRange e) h

theorem active_iff (e : Fin E) :
    e ∈ lora_active_slices A B ↔ A e ≠ 0 ∧ B e ≠ 0 := by simp

theorem active_nodup : (lora_active_slices A B).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_finRange

attribute [local simp] delta_zero_A delta_zero_B
attribute [local grind =] delta_zero_A delta_zero_B

lemma left_zero (a : Matrix R I) (b : Matrix O R) (x : Fin I → ℚ) (o : Fin O)
    (h : a = 0) : delta a b x o = 0 := by
      subst h
      apply TundraAudit.LoRA.delta_zero_A

lemma right_zero (a : Matrix R I) (b : Matrix O R) (x : Fin I → ℚ) (o : Fin O)
    (h : b = 0) : delta a b x o = 0 := by
      subst h
      apply TundraAudit.LoRA.delta_zero_B

attribute [local grind =] left_zero right_zero

lemma delta_support (a : Matrix R I) (b : Matrix O R) (x : Fin I → ℚ) (o : Fin O)
    (h : delta a b x o ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
      refine ⟨?_, ?_⟩
      · intro h1
        subst h1
        aesop (add safe TundraAudit.LoRA.left_zero)
      · intro h1
        subst h1
        aesop (add safe TundraAudit.LoRA.left_zero)

attribute [local grind →] delta_support

lemma zero_factor (a : Matrix R I) (b : Matrix O R) (x : Fin I → ℚ) (o : Fin O)
    (h : a = 0 ∨ b = 0) : delta a b x o = 0 := by aesop (add safe TundraAudit.LoRA.delta_support)

lemma missing_factor (e : Fin E) (h : e ∉ lora_active_slices A B) :
    A e = 0 ∨ B e = 0 := by grind [TundraAudit.LoRA.lora_active_slices]

theorem inactive_delta (e : Fin E) (x : Fin I → ℚ) (o : Fin O)
    (h : e ∉ lora_active_slices A B) : delta (A e) (B e) x o = 0 := by
      apply TundraAudit.LoRA.zero_factor
      apply TundraAudit.LoRA.missing_factor; assumption

attribute [local grind =] active_iff

lemma disjoint_excludes (h : ∀ e, A e = 0 ∨ B e = 0) (e : Fin E) :
    e ∉ lora_active_slices A B := by
      intro h1
      simp only [TundraAudit.LoRA.lora_active_slices] at *
      have hc0 := h e
      first | linarith | grind

theorem disjoint_empty (h : ∀ e, A e = 0 ∨ B e = 0) :
    lora_active_slices A B = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x h1
      apply TundraAudit.LoRA.disjoint_excludes <;> assumption

/-- Per-pair contribution to host slab bytes, layer mask and launches. -/
def staging (scale : ℚ) (sa sb E m bit : ℕ) : ℕ × ℕ × ℕ :=
  if scale = 0 ∨ m = 0 then (0, 0, 0)
  else (slab_bytes 0 sa sb m E, 2^bit, 2)

theorem zero_scale_skips (sa sb n m bit : ℕ) : staging 0 sa sb n m bit = (0,0,0) := by refine Prod.ext ?_ ?_ <;> [rfl; refine Prod.ext ?_ ?_ <;> rfl]

lemma empty_staging (scale : ℚ) (sa sb n bit : ℕ) :
    staging scale sa sb n 0 bit = (0,0,0) := by simp_all [TundraAudit.LoRA.staging]

lemma disjoint_delta (h : ∀ e, A e = 0 ∨ B e = 0)
    (e : Fin E) (x : Fin I → ℚ) (o : Fin O) : delta (A e) (B e) x o = 0 := by aesop (add safe TundraAudit.LoRA.zero_factor)

lemma disjoint_staging (h : ∀ e, A e = 0 ∨ B e = 0) (scale : ℚ) (sa sb bit : ℕ) :
    staging scale sa sb E (lora_active_slices A B).length bit = (0,0,0) := by
      rw [TundraAudit.LoRA.disjoint_empty]
      · apply TundraAudit.LoRA.empty_staging
      · intro e
        aesop (add safe TundraAudit.LoRA.disjoint_empty)

attribute [local aesop safe apply] disjoint_empty disjoint_staging disjoint_delta

theorem disjoint_support_zero_overhead (h : ∀ e, A e = 0 ∨ B e = 0)
    (e : Fin E) (x : Fin I → ℚ) (o : Fin O) (scale : ℚ) (sa sb bit : ℕ) :
    lora_active_slices A B = [] ∧ delta (A e) (B e) x o = 0 ∧
    staging scale sa sb E (lora_active_slices A B).length bit = (0,0,0) := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.LoRA.disjoint_empty; assumption
      · refine ⟨?_, ?_⟩
        · apply TundraAudit.LoRA.disjoint_delta; assumption
        · apply TundraAudit.LoRA.disjoint_staging; assumption

/-- Sparse map entry. The dense path can use the expert id directly. -/
def map_index (active : List (Fin E)) (e : Fin E) : ℤ :=
  if e ∈ active then (active.idxOf e : ℤ) else -1

theorem map_index_active (l : List (Fin E)) (h : l.Nodup) (j : ℕ) (hj : j < l.length) :
    map_index l l[j] = j := by fun_induction List.get l ⟨j, hj⟩ generalizing j <;> simp_all [TundraAudit.LoRA.map_index]

theorem map_index_missing (l : List (Fin E)) (e : Fin E) (h : e ∉ l) :
    map_index l e = -1 := by simp_all [TundraAudit.LoRA.map_index]

/-- Read the original expert id stored at a packed position, skipping -1. -/
def packed_lookup (l : List (Fin E)) (e : Fin E) : Option (Fin E) :=
  if e ∈ l then l[l.idxOf e]? else none

theorem packed_hit (l : List (Fin E)) (e : Fin E) (h : e ∈ l) :
    packed_lookup l e = some e := by
      have h_inst := List.getElem?_idxOf h
      fun_induction List.get?Internal l (List.idxOf e l) generalizing e <;> simp_all [TundraAudit.LoRA.packed_lookup]

theorem packed_miss (l : List (Fin E)) (e : Fin E) (h : e ∉ l) :
    packed_lookup l e = none := by simp_all [TundraAudit.LoRA.packed_lookup]

noncomputable def packed_delta (e : Fin E) (x : Fin I → ℚ) (o : Fin O) :=
  match packed_lookup (lora_active_slices A B) e with
  | none => 0
  | some a => delta (A a) (B a) x o

attribute [local simp] packed_hit packed_miss packed_delta
attribute [local grind =] packed_hit packed_miss

lemma packed_present (e : Fin E) (x : Fin I → ℚ) (o : Fin O) (h : e ∈ lora_active_slices A B) :
    packed_delta A B e x o = delta (A e) (B e) x o := by aesop (add safe TundraAudit.LoRA.packed_hit)

lemma skipped_delta (e : Fin E) (x : Fin I → ℚ) (o : Fin O) (h : e ∉ lora_active_slices A B) :
    packed_delta A B e x o = 0 := by aesop (add safe TundraAudit.LoRA.packed_miss)

lemma packed_absent (e : Fin E) (x : Fin I → ℚ) (o : Fin O) (h : e ∉ lora_active_slices A B) :
    packed_delta A B e x o = delta (A e) (B e) x o := by linarith [TundraAudit.LoRA.skipped_delta A B e x o h, TundraAudit.LoRA.inactive_delta A B e x o h]

attribute [local grind =] packed_present packed_absent
attribute [local simp] packed_present packed_absent

lemma route_cases (e : Fin E) :
    e ∈ lora_active_slices A B ∨ e ∉ lora_active_slices A B := by apply Classical.em

attribute [-simp] packed_delta lora_active_slices
attribute [local aesop unsafe apply] packed_present packed_absent

lemma packed_cases (e : Fin E) (x : Fin I → ℚ) (o : Fin O)
    (h : e ∈ lora_active_slices A B ∨ e ∉ lora_active_slices A B) :
    packed_delta A B e x o = delta (A e) (B e) x o := by aesop (add safe TundraAudit.LoRA.route_cases)

@[simp] theorem packed_delta_eq (e : Fin E) (x : Fin I → ℚ) (o : Fin O) :
    packed_delta A B e x o = delta (A e) (B e) x o := by simp only [TundraAudit.LoRA.packed_cases, TundraAudit.LoRA.route_cases]

/-- t and dst are the selected source and scatter maps, including the
identity cases for down inputs and gate/up outputs respectively. -/

theorem compacted_moe_lora_exact (ids : ℕ → Fin E) (t dst : ℕ → ℕ)
    (x : ℕ → Fin I → ℚ) (y : ℕ → Fin O → ℚ) (i : ℕ) (o : Fin O) (scale : ℚ) :
    y (dst i) o + scale * packed_delta A B (ids i) (x (t i)) o =
    y (dst i) o + scale * delta (A (ids i)) (B (ids i)) (x (t i)) o := by simp

/-- The CLI accumulation is a left fold over already scaled deltas. -/

theorem stacked_linearity (y : ℚ) (ds : List ℚ) :
    ds.foldl (· + ·) y = y + ds.sum := by
      fun_induction List.foldl (fun x1 x2 => x1 + x2) y ds <;> simp_all
      rename_i x b l h
      rw [List.sum_eq_foldl]; ring

/-- Source and destination use the same mixed-radix encoding with
interchanged dimensions. The inverse works for either width. -/

theorem flat_index_divmod_iff (width pos row col : ℕ) (hw : 0 < width) :
    pos / width = row ∧ pos % width = col ↔ col + width * row = pos ∧ col < width := by exact Nat.div_mod_unique ‹_›

theorem flat_decode (w k o : ℕ) (ho : o < w) :
    (o + w*k) / w = k ∧ (o + w*k) % w = o := by
      refine ⟨?_, ?_⟩
      · fun_induction Nat.mul w k <;> simp_all
        rename_i x b h
        rw [Nat.add_mul_div_left]
        · linarith [Nat.add_mul_mod_self_left b b b, Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho]
        · linarith [Nat.add_mul_mod_self_left b b b, Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho]
      · aesop (add safe Nat.mod_eq_of_lt)

/-- Unflatten the GGUF index, exchange axes and flatten in device order. -/
def transposeIndex (outputs rank : ℕ) : Fin (outputs * rank) ≃ Fin (rank * outputs) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin outputs) (Fin rank)).trans finProdFinEquiv)

theorem flat_index_bijection (outputs rank : ℕ) :
    Function.Bijective (transposeIndex outputs rank) := by apply Equiv.bijective

theorem transpose_on_pair (o : Fin O) (k : Fin R) :
    transposeIndex O R (finProdFinEquiv (o,k)) = finProdFinEquiv (k,o) := by fun_induction Nat.mul R O <;> simp_all [TundraAudit.LoRA.transposeIndex]

theorem gguf_flat_address (o : Fin O) (k : Fin R) :
    (finProdFinEquiv (o,k)).val = o.val * R + k.val := by simp only [_root_.finProdFinEquiv_apply_val, _root_.mul_comm, _root_.add_comm]

def transposed (src : ℕ → ℚ) (n_out rank pos : ℕ) :=
  src (pos % n_out * rank + pos / n_out)

lemma transpose_mod (w k o : ℕ) (ho : o < w) : (k*w + o) % w = o := by aesop (add safe Nat.mod_eq_of_lt)

lemma transpose_div_left (w k o : ℕ) (hw : 0 < w) (ho : o < w) : (w*k + o) / w = k := by
  fun_induction Nat.mul w k <;> simp_all
  rename_i x b h
  rw [Nat.mul_add_div]
  · linarith [Nat.mul_add_div hw b b, Nat.div_eq_of_lt ho]
  · exact of_eq_true (eq_true hw)

lemma transpose_div (w k o : ℕ) (ho : o < w) : (k*w + o) / w = k := by
  apply Nat.div_eq_of_lt_le
  · simp
  · linarith [Nat.mul_comm o o]

lemma transpose_at (src : ℕ → ℚ) (w r pos o k : ℕ)
    (hm : pos % w = o) (hd : pos / w = k) :
    transposed src w r pos = src (o*r+k) := by
      subst hm
      subst hd
      rfl

attribute [local simp] transpose_mod transpose_div transposed
attribute [local grind =] transpose_mod transpose_div transposed

theorem coalesced_B_read (src : ℕ → ℚ) (n_out rank o k : ℕ) (ho : o < n_out) :
    transposed src n_out rank (k*n_out + o) = src (o*rank + k) := by
      apply TundraAudit.LoRA.transpose_at
      · apply TundraAudit.LoRA.transpose_mod; assumption
      · apply TundraAudit.LoRA.transpose_div; assumption

/-- Shape witness for a layer-0 MoeGateExps F32 pair with rank 1, all
weights one, alpha=user_scale=1 and 64 experts. Device services are
assumed successful. The two payload sizes are in bytes. -/
def bank_checks (width ff rows a_bytes b_bytes : ℤ) : Prop :=
  admitted 64 rows ff ∧ 0 < width ∧ 32 ∣ width ∧
  a_bytes = 64 * width * 1 * 4 ∧ b_bytes = 64 * ff * 1 * 4 ∧
  width * 1 * 4 ≤ a_bytes / 64 ∧ ff * 1 * 4 ≤ b_bytes / 64 ∧
  0 < moe_rows 64 * 1 * 4

theorem top64_pair_sizes : bank_checks 6656 16384 131072 1703936 4194304 := by
  have := @TundraAudit.LoRA.top64_admitted
  grind [TundraAudit.LoRA.bank_checks, TundraAudit.LoRA.admitted]

theorem glimmer_pair_sizes : bank_checks 6656 19968 107550 1703936 5111808 := by
  unfold TundraAudit.LoRA.bank_checks at *
  refine ⟨?_, ?_⟩
  · unfold TundraAudit.LoRA.admitted at *
    refine ⟨?_, ?_⟩
    · omega
    · refine ⟨?_, ?_⟩
      · first | assumption | rfl
      · refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · decide
          · refine ⟨?_, ?_⟩
            · omega
            · omega
  · refine ⟨?_, ?_⟩
    · omega
    · refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · first | assumption | rfl
        · refine ⟨?_, ?_⟩
          · first | assumption | rfl
          · refine ⟨?_, ?_⟩
            · first | assumption | rfl
            · refine ⟨?_, ?_⟩
              · first | assumption | rfl
              · simp at *
                decide

/-- Coverage for a grouped subinterval, including any nonzero PCIe offset.
The quotient and remainder give a witness and characterize *every* visit. -/

lemma relative_visit (i lo stride : ℤ) (hlo : lo ≤ i) (hs : 0 < stride) :
    0 ≤ (i - lo) / stride ∧ 0 ≤ (i - lo) % stride ∧ (i - lo) % stride < stride ∧
    (i - lo) % stride + stride * ((i - lo) / stride) = i - lo := by
      refine ⟨?_, ?_⟩
      · positivity
      · refine ⟨?_, ?_⟩
        · exact Int.emod_nonneg (i - lo) (LT.lt.ne' hs)
        · refine ⟨?_, ?_⟩
          · have := @TundraAudit.LoRA.grid_stride_visit
            aesop (add safe TundraAudit.LoRA.grid_stride_visit)
          · have := @TundraAudit.LoRA.grid_stride_divmod_iff
            exact Int.emod_add_mul_ediv _ _

def unique_visit (d s q lane : ℤ) : Prop :=
  d / s = q ∧ d % s = lane ↔ lane + s * q = d ∧ 0 ≤ lane ∧ lane < s

lemma visit_characterization (d s q lane : ℤ) (hs : 0 < s) : unique_visit d s q lane := by apply TundraAudit.LoRA.grid_stride_divmod_iff; assumption

theorem interval_exactly_once (lo hi i stride q lane : ℤ)
    (hlo : lo ≤ i) (_hhi : i < hi) (hs : 0 < stride) :
    (0 ≤ (i - lo) / stride ∧ 0 ≤ (i - lo) % stride ∧ (i - lo) % stride < stride ∧
    (i - lo) % stride + stride * ((i - lo) / stride) = i - lo) ∧
    unique_visit (i - lo) stride q lane := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · positivity
        · refine ⟨?_, ?_⟩
          · (have h_inst := TundraAudit.LoRA.relative_visit i lo stride hlo hs; simp only [h_inst])
          · refine ⟨?_, ?_⟩
            · (have h_inst := TundraAudit.LoRA.relative_visit i lo stride hlo hs; simp only [h_inst])
            · (have h_inst := TundraAudit.LoRA.relative_visit i lo stride hlo hs; simp only [h_inst])
      · apply TundraAudit.LoRA.visit_characterization; assumption

/-- Different ranks can share a slot. Input and output widths agree. -/
structure Adapter (n_in n_out : ℕ) where
  rank : ℕ
  scale : ℚ
  a : Matrix rank n_in
  b : Matrix n_out rank

def contribution (x : Fin I → ℚ) (o : Fin O) (l : Adapter I O) :=
  l.scale * delta l.a l.b x o

def apply_stack (ls : List (Adapter I O)) (x : Fin I → ℚ) (y : ℚ) (o : Fin O) :=
  (ls.map (contribution x o)).foldl (· + ·) y

theorem stacked_lora_exact (ls : List (Adapter I O)) (x : Fin I → ℚ) (y : ℚ) (o : Fin O) :
    apply_stack ls x y o = y + (ls.map (contribution x o)).sum := by apply TundraAudit.LoRA.stacked_linearity

def stride64 (rows ff : ℤ) := 256 * grid64 rows ff

lemma grid64_positive (rows ff : ℤ) (hr : 1 ≤ rows) (hf : 1 ≤ ff) :
    1 ≤ grid64 rows ff := by apply TundraAudit.LoRA.launch_nonempty <;> assumption

lemma stride64_positive (rows ff : ℤ) (hr : 1 ≤ rows) (hf : 1 ≤ ff) :
    0 < stride64 rows ff := by
      apply Int.mul_pos
      · simp
      · apply TundraAudit.LoRA.grid64_positive <;> assumption

/-- For i in the owned half-open range, div and mod specify a legal
iteration and thread, and no other pair produces the same offset. -/
def visit_certificate (d stride q lane : ℤ) : Prop :=
  (0 ≤ d / stride ∧ 0 ≤ d % stride ∧ d % stride < stride ∧
   d % stride + stride * (d / stride) = d) ∧ unique_visit d stride q lane

lemma certify_visit (d stride q lane : ℤ) (hd : 0 ≤ d) (hs : 0 < stride) :
    visit_certificate d stride q lane := by grind [TundraAudit.LoRA.visit_certificate, TundraAudit.LoRA.grid_stride_visit, TundraAudit.LoRA.visit_characterization]

theorem routed_swiglu_int64_exactly_once (rows ff first last i q lane : ℤ)
    (hr : 1 ≤ rows) (hf : 1 ≤ ff) (hlo : first * ff ≤ i) (_hhi : i < last * ff) :
    visit_certificate (i - first * ff) (stride64 rows ff) q lane := by
      apply TundraAudit.LoRA.certify_visit
      · linarith [TundraAudit.LoRA.stride64_positive ff ff hf hf]
      · apply TundraAudit.LoRA.stride64_positive <;> assumption

end TundraAudit.LoRA
