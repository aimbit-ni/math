-- SPDX-License-Identifier: MIT
import MfAudit.Basic

/-! Five-bit Profile U, integer reciprocal division, and the two-plane CUDA cost model. -/
namespace MfAudit.MF5

def shiftMagic (s μ : ℕ) := (2^s + μ - 1) / μ
def approxQ (s μ a : ℕ) := a * shiftMagic s μ / 2^s

theorem bad25 : 2097143 < 2^21 ∧ approxQ 25 21 2097143 = 99864 ∧
    2097143 / 21 = (99863 : ℕ) := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

theorem shiftTable : decide (∀ s : Fin 26, approxQ s.val 21 2097143 ≠ 2097143 / 21) = true := by rfl

theorem allSmallerFail : ∀ s : Fin 26, approxQ s.val 21 2097143 ≠ 2097143 / 21 := by simpa using MfAudit.MF5.shiftTable

theorem floorLo (a d : ℕ) : a / d * d ≤ a := by apply Nat.div_mul_le_self

theorem floorHi (a d : ℕ) (hd : 0 < d) : a < a / d * d + d := by exact Nat.lt_div_mul_add ‹_›

theorem ceilingUpper (μ : ℕ) : shiftMagic 26 μ * μ ≤ 2^26 + μ - 1 := by apply Nat.div_mul_le_self

theorem ceilingLower (μ : ℕ) (h : 0 < μ) :
    2^26 + μ - 1 < shiftMagic 26 μ * μ + μ := by exact Nat.lt_div_mul_add ‹_›

theorem ceilHi (μ : ℕ) : shiftMagic 26 μ * μ ≤ 67108864 + μ - 1 := by apply MfAudit.MF5.ceilingUpper

theorem ceilLo (μ : ℕ) (h : 0 < μ) :
    67108864 + μ - 1 < shiftMagic 26 μ * μ + μ := by exact MfAudit.MF5.ceilingLower ‹_› ‹_›

theorem recoverLower (g d : ℕ) (h : 67108864 + d - 1 < g*d+d) :
    67108864 ≤ g*d := by omega

theorem magicLo (μ : ℕ) (h : 0 < μ) : 67108864 ≤ shiftMagic 26 μ * μ := by exact MfAudit.MF5.recoverLower (MfAudit.MF5.shiftMagic 26 μ) μ (MfAudit.MF5.ceilLo μ h)

theorem magicHi (μ : ℕ) : shiftMagic 26 μ * μ < 67108864 + μ := by
  have fact2 : shiftMagic 26 μ * μ ≤ 2 ^ 26 + μ - 1 := by apply MfAudit.MF5.ceilingUpper
  omega

theorem reciprocalBounds (μ : ℕ) (h : 0 < μ) :
    67108864 ≤ shiftMagic 26 μ * μ ∧ shiftMagic 26 μ * μ < 67108864 + μ := by
      refine ⟨?_, ?_⟩
      · exact MfAudit.MF5.magicLo ‹_› ‹_›
      · apply MfAudit.MF5.magicHi

theorem lowerScaled (a d q g : ℕ) (hq : q*d ≤ a) (hg : 67108864 ≤ g*d) :
    q*67108864*d ≤ a*g*d := by nlinarith

theorem upperScaled (a d q g : ℕ) (ha : a < 2097152) (hd : d ≤ 31)
    (hq : a < q*d + d) (hg : g*d < 67108864+d) :
    a*g*d < (q+1)*67108864*d := by nlinarith

theorem cancelScaled (x q d : ℕ) (hd : 0 < d)
    (hl : q*67108864*d ≤ x*d) (hu : x*d < (q+1)*67108864*d) :
    x / 67108864 = q := by aesop (add safe Nat.div_eq_of_lt_le)

theorem pos16 (μ : ℕ) (lo : 16 ≤ μ) : 0 < μ := by omega

theorem productLo (a μ : ℕ) (lo : 16 ≤ μ) :
    (a/μ)*67108864*μ ≤ a*shiftMagic 26 μ*μ := by exact MfAudit.MF5.lowerScaled a μ (a / μ) (MfAudit.MF5.shiftMagic 26 μ) (MfAudit.MF5.floorLo a μ) (MfAudit.MF5.magicLo μ (MfAudit.MF5.pos16 μ lo))

theorem productHi (a μ : ℕ) (ha : a < 2097152) (lo : 16 ≤ μ) (hi : μ ≤ 31) :
    a*shiftMagic 26 μ*μ < (a/μ+1)*67108864*μ := by exact MfAudit.MF5.upperScaled a μ (a / μ) (MfAudit.MF5.shiftMagic 26 μ) ha hi (MfAudit.MF5.floorHi a μ (MfAudit.MF5.pos16 μ lo)) (MfAudit.MF5.magicHi μ)

theorem exact26 (a μ : ℕ) (ha : a < 2097152) (lo : 16 ≤ μ) (hi : μ ≤ 31) :
    approxQ 26 μ a = a / μ := by
      simp [MfAudit.MF5.approxQ]
      exact MfAudit.MF5.cancelScaled (a * MfAudit.MF5.shiftMagic 26 μ) (a / μ) μ (MfAudit.MF5.pos16 μ lo) (MfAudit.MF5.productLo a μ lo) (MfAudit.MF5.productHi a μ ha lo hi)

theorem scaleCap (g d : ℕ) (lo : 16 ≤ d) (hu : g*d < 67108864 + d) :
    g ≤ 4194304 := by nlinarith

theorem magicBound (μ : ℕ) (lo : 16 ≤ μ) : shiftMagic 26 μ ≤ 4194304 := by nlinarith [MfAudit.MF5.magicHi μ]

theorem widths (a μ : ℕ) (ha : a < 2097152) (lo : 16 ≤ μ) :
    shiftMagic 26 μ ≤ 4194304 ∧ a * shiftMagic 26 μ < 8796093022208 := by
      refine ⟨?_, ?_⟩
      · exact MfAudit.MF5.magicBound ‹_› ‹_›
      · nlinarith [MfAudit.MF5.magicBound μ lo]

theorem scaleStep : (1 / 8 : ℚ) = 2 * (1 / 16) := by norm_num

theorem fusedLimits (μ : ℕ) :
    (256 * μ ≤ 32767 ↔ μ ≤ 127) ∧ (512 * μ ≤ 32767 ↔ μ ≤ 63) ∧
    (256 * μ ≤ 65535 ↔ μ ≤ 255) ∧ (512 * μ ≤ 65535 ↔ μ ≤ 127) := by
      refine ⟨?_, ?_⟩
      · constructor
        · intro h
          omega
        · intro h
          omega
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h
            omega
          · intro h
            omega
        · refine ⟨?_, ?_⟩
          · constructor
            · intro h
              omega
            · intro h
              omega
          · constructor
            · intro h
              omega
            · intro h
              omega

theorem fused31 : 256 * 31 = 7936 ∧ 2 * 256 * 31 = 15872 ∧ 15872 < 32768 := by
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · omega

def knee (r : ℕ) := 8 + r
def gridNode (r m : ℕ) := decodeU (knee r) m
def peak (r : ℕ) := gridNode r 15
def factor (r m : ℕ) :=
  if knee r ≤ m && gridNode r m % 2 == 0 then gridNode r m / 2 else gridNode r m
def maxFactor (r : ℕ) := ((List.range 16).map (factor r)).foldl max 0
def horizon (r : ℕ) := 2147483647 / (peak r * peak r)
def profile (r : ℕ) := (knee r, peak r, maxFactor r, horizon r)

theorem splits : ((List.range 17).filter fun r => 16 % r == 0 && (16 / r) % 2 == 0) =
    [1,2,4,8] := by rfl

theorem halfEven (h : ℕ) (he : h%2 = 0) : 2*(h/2) = h := by omega

theorem kneeIdentity (h r : ℕ) (hc : h*r = 16) (he : h%2 = 0) :
    (h/2 + 1)*r = 8+r := by nlinarith [MfAudit.MF5.halfEven h he]

theorem profile1 : profile 1 = (9,21,21,4869577) := by rfl
theorem profile2 : profile 2 = (10,20,10,5368709) := by rfl
theorem profile4 : profile 4 = (12,18,11,6628035) := by rfl
theorem profile8 : profile 8 = (16,15,15,9544371) := by rfl

theorem oddTail : gridNode 1 10 = 11 ∧ gridNode 1 15 = 21 ∧ gridNode 1 15 % 2 = 1 := by
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · rfl
theorem endpointException : peak 8 ≠ 22 - 8 := by
  intro h
  contradiction

theorem swar (m t : ℕ) (hm : m ≤ 15) (ht : t ≤ 16) :
    m + (128 - t) < 256 ∧ (128 ≤ m + (128 - t) ↔ t ≤ m) ∧
    m + (if 128 ≤ m + (128 - t) then (m + (128 - t)) % 128 else 0) = decodeU t m := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h
            omega
          · intro h
            omega
        · grind [MfAudit.decodeU]

theorem byteSafe (m t : ℕ) (hm : m ≤ 15) : decodeU t m ≤ 30 := by grind [MfAudit.decodeU]

theorem xmad (b k : ℕ) : b*k*127 ≤ 32767 ↔ b*k ≤ 258 := by
  constructor
  · intro h
    omega
  · intro h
    omega
theorem blockCuts (k : ℕ) : (8*k*127 ≤ 32767 ↔ k ≤ 32) ∧
    (16*k*127 ≤ 32767 ↔ k ≤ 16) ∧ (32*k*127 ≤ 32767 ↔ k ≤ 8) := by
      refine ⟨?_, ?_⟩
      · constructor
        · intro h
          omega
        · intro h
          omega
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h
            omega
          · intro h
            omega
        · constructor
          · intro h
            omega
          · intro h
            omega

def fits (b : ℕ) := [1,2,4,8].filter fun r => b * peak r * 127 ≤ 32767
theorem feasible : fits 8 = [1,2,4,8] ∧ fits 16 = [8] ∧ fits 32 = [] := by
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · rfl

/- Adjacent gaps, in lattice units. The half-gap radius and cubic moment use unit peak. -/
def gaps (r : ℕ) := (List.range 15).map fun i => gridNode r (i+1) - gridNode r i
/-- Half of the largest gap, relative to the peak. The peak `gridNode r 15` is at least `15`, so the denominator is never zero. -/
def radius (r : ℕ) : ℚ := ((gaps r).foldl max 0 : ℕ) / (2 * (peak r : ℚ))
/-- Mean squared rounding error under a uniform density, relative to the peak. The denominator is never zero, because the peak is
at least `15`. -/
def mse (r : ℕ) : ℚ :=
  (((gaps r).map fun g => g^3).sum : ℕ) / (12 * (peak r : ℚ)^3)

theorem risks1 : radius 1 = 1/21 ∧ mse 1 = 19/37044 := by
  refine ⟨?_, ?_⟩
  · ((try simp only); decide +kernel)
  · ((try simp only); decide +kernel)
theorem risks2 : radius 2 = 1/20 ∧ mse 2 = 1/1920 := by
  refine ⟨?_, ?_⟩
  · ((try simp only); decide +kernel)
  · ((try simp only); decide +kernel)
theorem risks4 : radius 4 = 1/18 ∧ mse 4 = 1/1944 := by
  refine ⟨?_, ?_⟩
  · ((try simp only); decide +kernel)
  · ((try simp only); decide +kernel)
theorem risks8 : radius 8 = 1/30 ∧ mse 8 = 1/2700 := by
  refine ⟨?_, ?_⟩
  · ((try simp only); decide +kernel)
  · ((try simp only); decide +kernel)
theorem radiusOrder : radius 8 < radius 1 ∧ radius 1 < radius 2 ∧ radius 2 < radius 4 := by
  refine ⟨?_, ?_⟩
  · ((try simp only); decide +kernel)
  · refine ⟨?_, ?_⟩
    · ((try simp only); decide +kernel)
    · ((try simp only); decide +kernel)
theorem mseOrder : mse 8 < mse 1 ∧ mse 1 < mse 4 ∧ mse 4 < mse 2 := by
  refine ⟨?_, ?_⟩
  · ((try simp only); decide +kernel)
  · refine ⟨?_, ?_⟩
    · ((try simp only); decide +kernel)
    · ((try simp only); decide +kernel)

theorem peakExpanded (r : ℕ) : peak r = 15 + (15 - (8+r)) := by rfl

theorem clipKnee (r : ℕ) : 15 + (15 - (8+r)) = max 15 (22-r) := by omega

theorem endpointFormula (r : ℕ) : peak r = max 15 (22-r) := by apply MfAudit.MF5.clipKnee

theorem nodeStrict (t i j : ℕ) (h : i < j) : decodeU t i < decodeU t j := by grind [MfAudit.decodeU]

theorem integerHorizon (n k : ℕ) (hk : k > 0) :
    n * (k*k) ≤ 2147483647 ↔ n ≤ 2147483647 / (k*k) := by
      constructor
      · intro h
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hk hk)).mpr h
      · intro h
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hk hk)).mp h

theorem mantissaSteps : ((List.range 8).map (fun i : ℕ => (1 : ℚ) / (8 + (i : ℚ)))).foldl max 0 = 1/8 ∧
    ((List.range 16).map (fun i : ℕ => (1 : ℚ) / (16 + (i : ℚ)))).foldl max 0 = 1/16 := by
      refine ⟨?_, ?_⟩
      · ((try simp only [*]); decide +kernel)
      · ((try simp only [*]); decide +kernel)

theorem uniformCodes : (List.range 16).map (gridNode 8) = List.range 16 := by rfl

theorem factorExact : decide (∀ r : Fin 9, ∀ m : Fin 16,
    gridNode r.val m.val = factor r.val m.val ∨ gridNode r.val m.val = 2 * factor r.val m.val) = true := by rfl

/-- The uniform winner, with the unscaled unit interpolated between MF4 and MF6. -/
def winner : MfParams := ⟨5,2,8,knee 8,peak 8,2⟩
def signedCode (c : ℕ) : ℤ :=
  if c < 16 then (gridNode 8 (c%16) : ℤ) else -(gridNode 8 (c%16) : ℤ)
def weighted (T c : ℕ) : ℤ := T * signedCode c

theorem distinctValues : ((List.range 32).map signedCode).eraseDups.length = 31 := by first | assumption | rfl | contradiction
theorem weightedRange : decide (∀ c : Fin 32, |weighted 256 c.val| ≤ 3840) = true := by rfl

def lowPlane (m : ℕ) := if decodeU 72 m ≤ 127 then decodeU 72 m else 0
theorem planePeak : ((List.range 128).map lowPlane).foldl max 0 = 126 := by · ((try simp only); decide +kernel)
theorem actualXmad (b k : ℕ) : b*k*126 ≤ 32767 ↔ b*k ≤ 260 := by
  constructor
  · intro h
    omega
  · intro h
    omega

theorem epilogueTop : 31*48126 = 1491906 ∧ 2^20 < 1491906 ∧ 1491906 < 2^21 ∧
    31*48126*2^15 < 2^36 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · omega
          · omega

theorem widenedCode (x i : ℕ) (hx : x ≤ 15) (hi : i ≤ 15) :
    16*x+i ≤ 255 ∧ (16*x+i)/16 = x ∧ (16*x+i)%16 = i := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · omega

end MfAudit.MF5
