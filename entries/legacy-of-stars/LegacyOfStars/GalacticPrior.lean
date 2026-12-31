-- SPDX-License-Identifier: MIT
import LegacyOfStars.Basic

/-!
# The galactic prior of Legacy of Stars

Formal model of the civilization roll of `mikhashev/legacy-of-stars-2` at commit `ca8b95e0`:

* the habitability weight by spectral class (`src/legacy_of_stars_v3.py:194-211`),
* the star counts of `data/star_catalog.json` by weight, within 10, 20, 60 and 160 light-years,
* the far-band distance prior (`src/legacy_of_stars_v3.py:231-247`),
* the general law `1 - (1 - ε)^M` for `M` independent habitable stars.

## What the catalog theorems say

The engine rolls `rng.random() < BASE_CIV_CHANCE * habitability_weight * distance_prior`
independently for each star. The numerical theorems are exact statements about this roll, that is,
they are conditional on the calibrated game constant `BASE_CIV_CHANCE = 0.32`. They are not
measurements of the real solar neighborhood. The later "silence ends" re-roll of the engine is not
part of the model. The last section makes no use of the game constants, but it does assume
independent stars with one common positive rate `ε`.
-/

namespace LegacyOfStars.GalacticPrior

/-! ## Spectral habitability weight -/

/-- Spectral classes told apart by `habitability_weight`. `WhiteDwarf` stands for every type that
starts with `D`, and `Unknown` for a nonempty type that cannot be parsed. A missing or empty type,
for which the engine returns `1.0`, does not occur in the catalog and is not modeled. -/
inductive SpectralClass
  | G | K | M | F | A | O | B | L | T | Y | WhiteDwarf | Unknown
  deriving DecidableEq, Repr

/-- Luminosity classes told apart by `habitability_weight`: `V`, `IV`, `IV-V` and `III`. -/
inductive LuminosityClass
  | MainSeq | Subgiant | SubgiantMainSeq | Giant
  deriving DecidableEq, Repr

/-- `_HABITABILITY_BY_CLASS` with the fallback `_UNKNOWN_CLASS_WEIGHT = 0.5`
(`src/legacy_of_stars_v3.py`). -/
def classWeight : SpectralClass → ℚ
  | .G | .K => 1
  | .M | .F => 3 / 5
  | .A => 1 / 10
  | .O | .B | .L | .T | .Y | .WhiteDwarf => 0
  | .Unknown => 1 / 2

/-- `habitability_weight` (`src/legacy_of_stars_v3.py:194-211`) in the evaluation order of the
engine: white dwarf, then `O`/`B`, then giant, then subgiant, then the class table. -/
def habitabilityWeight (sc : SpectralClass) (lc : LuminosityClass) : ℚ :=
  if sc = .WhiteDwarf then 0
  else if sc = .O ∨ sc = .B then 0
  else if lc = .Giant then 0
  else if lc = .Subgiant then 1 / 2
  else classWeight sc

/-- There are twelve spectral classes. -/
lemma spectralClass_cases (sc : SpectralClass) :
    sc = .G ∨ sc = .K ∨ sc = .M ∨ sc = .F ∨ sc = .A ∨ sc = .O ∨ sc = .B ∨ sc = .L ∨ sc = .T ∨
      sc = .Y ∨ sc = .WhiteDwarf ∨ sc = .Unknown := by
        cases sc
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num

/-- The class table has five different entries. -/
lemma classWeight_mem_values (sc : SpectralClass) :
    classWeight sc = 1 ∨ classWeight sc = 3 / 5 ∨ classWeight sc = 1 / 2 ∨
      classWeight sc = 1 / 10 ∨ classWeight sc = 0 := by
        simp [classWeight]
        aesop (add safe spectralClass_cases)

/-- The weight is `0`, the subgiant weight or the entry of the class table. -/
lemma habitabilityWeight_cases (sc : SpectralClass) (lc : LuminosityClass) :
    habitabilityWeight sc lc = 0 ∨ habitabilityWeight sc lc = 1 / 2 ∨
      habitabilityWeight sc lc = classWeight sc := by cases lc <;> first | rfl | decide | (norm_num [LegacyOfStars.GalacticPrior.habitabilityWeight, LegacyOfStars.GalacticPrior.classWeight] at *; done) | (simp_all [LegacyOfStars.GalacticPrior.habitabilityWeight, LegacyOfStars.GalacticPrior.classWeight]; done) | grind [LegacyOfStars.GalacticPrior.habitabilityWeight, LegacyOfStars.GalacticPrior.classWeight]

/-- A number with one of the five weights lies in `[0, 1]`. -/
lemma weight_value_bounds (w : ℚ) (h : w = 1 ∨ w = 3 / 5 ∨ w = 1 / 2 ∨ w = 1 / 10 ∨ w = 0) :
    0 ≤ w ∧ w ≤ 1 := by
      refine ⟨?_, ?_⟩
      · (
          aesop (add safe spectralClass_cases)
          norm_num
        )
      · aesop (add safe spectralClass_cases)
        · norm_num
        · norm_num
        · norm_num

/-- The class table has no negative entry and none above `1`. -/
lemma classWeight_bounds (sc : SpectralClass) : 0 ≤ classWeight sc ∧ classWeight sc ≤ 1 := by exact ⟨(weight_value_bounds _ (classWeight_mem_values sc)).1, (weight_value_bounds _ (classWeight_mem_values sc)).2⟩

/-- The weight only takes the five values by which `CatalogStratum` counts the stars. -/
theorem habitabilityWeight_mem_values (sc : SpectralClass) (lc : LuminosityClass) :
    habitabilityWeight sc lc = 1 ∨ habitabilityWeight sc lc = 3 / 5 ∨
      habitabilityWeight sc lc = 1 / 2 ∨ habitabilityWeight sc lc = 1 / 10 ∨
      habitabilityWeight sc lc = 0 := by
        have := @habitabilityWeight_cases
        have := @classWeight_mem_values
        grind (splits := 4) (ematch := 3)

/-- The habitability weight is never negative (`src/legacy_of_stars_v3.py:194-211`). -/
theorem habitabilityWeight_nonneg (sc : SpectralClass) (lc : LuminosityClass) :
    0 ≤ habitabilityWeight sc lc := by exact (weight_value_bounds _ (habitabilityWeight_mem_values sc lc)).1

/-- The habitability weight is at most `1` (`src/legacy_of_stars_v3.py:194-211`). -/
theorem habitabilityWeight_le_one (sc : SpectralClass) (lc : LuminosityClass) :
    habitabilityWeight sc lc ≤ 1 := by exact (weight_value_bounds _ (habitabilityWeight_mem_values sc lc)).2

/-- Regulus (`B8IV` in `data/star_catalog.json`) has weight `0`: the `O`/`B` test runs before the
subgiant test (`src/legacy_of_stars_v3.py:194-211`). -/
theorem regulus_B8IV_sterile : habitabilityWeight .B .Subgiant = 0 := by simp [habitabilityWeight]

/-- Procyon (`F5IV-V` in `data/star_catalog.json`) is scored as a main-sequence star, not as a
subgiant (`src/legacy_of_stars_v3.py:194-211`). -/
theorem procyon_F5IV_V_main_seq : habitabilityWeight .F .SubgiantMainSeq = 3 / 5 := by first | assumption | rfl | contradiction

/-- Van Maanen's Star (`DZ8` in `data/star_catalog.json`) has weight `0`, as has every white dwarf,
whatever the luminosity class (`src/legacy_of_stars_v3.py:194-211`). -/
theorem white_dwarf_van_maanen_sterile (lc : LuminosityClass) :
    habitabilityWeight .WhiteDwarf lc = 0 := by simp [habitabilityWeight]

/-- Pollux (`K0III` in `data/star_catalog.json`) has weight `0`, as has every giant, whatever the
spectral class (`src/legacy_of_stars_v3.py:194-211`). -/
theorem red_giant_pollux_sterile (sc : SpectralClass) :
    habitabilityWeight sc .Giant = 0 := by simp [habitabilityWeight]

/-! ## Catalog strata -/

/-- Star counts of a part of `data/star_catalog.json` by habitability weight
`1`, `3/5`, `1/2`, `1/10` and `0`. -/
structure CatalogStratum where
  /-- stars of weight `1` -/
  n10 : ℕ
  /-- stars of weight `3/5` -/
  n06 : ℕ
  /-- stars of weight `1/2` -/
  n05 : ℕ
  /-- stars of weight `1/10` -/
  n01 : ℕ
  /-- stars of weight `0` -/
  n00 : ℕ
  deriving DecidableEq, Repr

/-- The 8 catalog stars within 10 light-years: Alpha Centauri (`G2V`), six M dwarfs and Sirius
(`A1V`). -/
def stratum10LY : CatalogStratum := ⟨1, 6, 0, 1, 0⟩

/-- The 49 catalog stars within 20 light-years, the reach of the first telescope tier. -/
def stratum20LY : CatalogStratum := ⟨13, 32, 1, 2, 1⟩

/-- The 85 catalog stars within 60 light-years, where `distance_prior` is identically `1`. -/
def stratum60LY : CatalogStratum := ⟨30, 40, 5, 6, 4⟩

/-- The full catalog of 94 stars within 160 light-years. -/
def stratum160LY : CatalogStratum := ⟨35, 41, 5, 7, 6⟩

/-- Number of stars of a stratum. -/
def totalStars (s : CatalogStratum) : ℕ := s.n10 + s.n06 + s.n05 + s.n01 + s.n00

/-- Number of stars of positive habitability weight. -/
def habitableStars (s : CatalogStratum) : ℕ := s.n10 + s.n06 + s.n05 + s.n01

/-- Sum of the habitability weights of a stratum. -/
def weightSum (s : CatalogStratum) : ℚ :=
  s.n10 + s.n06 * (3 / 5) + s.n05 * (1 / 2) + s.n01 * (1 / 10)

/-- Expected number of civilizations at base chance `p`, where `distance_prior = 1`. -/
def expectedCivs (p : ℚ) (s : CatalogStratum) : ℚ := p * weightSum s

/-- Probability that no star of the stratum hosts a civilization, for independent rolls of chance
`p * weight`. This is the roll of the engine only where `distance_prior = 1`, that is, for strata
within 60 light-years. -/
def probNoETI (p : ℚ) (s : CatalogStratum) : ℚ :=
  (1 - p) ^ s.n10 * (1 - p * (3 / 5)) ^ s.n06 * (1 - p * (1 / 2)) ^ s.n05 *
    (1 - p * (1 / 10)) ^ s.n01

/-- Probability that at least one star of the stratum hosts a civilization. -/
def probExistsETI (p : ℚ) (s : CatalogStratum) : ℚ := 1 - probNoETI p s

/-- `BASE_CIV_CHANCE = 0.32` (`src/legacy_of_stars_v3.py:182`). -/
def baseCivChance : ℚ := 8 / 25

/-- Share of civilizations not rolled extinct at creation, from
`EXTINCT_AT_CREATION_CHANCE = 0.15` (`src/legacy_of_stars_v3.py:190`). -/
def livingShare : ℚ := 1 - 3 / 20

/-- Chance that a star of weight `1` hosts a civilization that is not extinct at creation. -/
def livingCivChance : ℚ := (8 / 25) * (17 / 20)

/-- The living chance is the base chance times the living share, exactly `34/125 = 0.272`
(`src/legacy_of_stars_v3.py:182,190`). -/
theorem livingCivChance_eq :
    livingCivChance = baseCivChance * livingShare ∧ livingCivChance = 34 / 125 := by
      refine ⟨?_, ?_⟩
      · (simp only [livingCivChance, baseCivChance, livingShare]; ring1)
      · (simp only [livingCivChance]; ring1)

/-- One minus a weighted chance lies in `[0, 1]`. -/
lemma one_sub_mul_unit (p c : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ 1 - p * c ∧ 1 - p * c ≤ 1 := by
      refine ⟨?_, ?_⟩
      · nlinarith [mul_nonneg hc0 hc0, mul_le_one₀ hc1 hc0 hc1]
      · nlinarith [mul_nonneg hc0 hc0, mul_le_one₀ hc1 hc0 hc1]

/-- Powers of a number in `[0, 1]` stay in `[0, 1]`. -/
lemma pow_unit (x : ℚ) (n : ℕ) (h : 0 ≤ x ∧ x ≤ 1) : 0 ≤ x ^ n ∧ x ^ n ≤ 1 := by exact ⟨pow_nonneg h.1 n, pow_le_one₀ h.1 h.2⟩

/-- Products of numbers in `[0, 1]` stay in `[0, 1]`. -/
lemma mul_unit (x y : ℚ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x * y ∧ x * y ≤ 1 := by exact ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩

/-- The factor of `n` stars of weight `c` is a probability. -/
lemma factor_unit (p c : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ (1 - p * c) ^ n ∧ (1 - p * c) ^ n ≤ 1 := by exact ⟨(pow_unit _ n ⟨(one_sub_mul_unit p c h0 h1 hc0 hc1).1, (one_sub_mul_unit p c h0 h1 hc0 hc1).2⟩).1, (pow_unit _ n ⟨(one_sub_mul_unit p c h0 h1 hc0 hc1).1, (one_sub_mul_unit p c h0 h1 hc0 hc1).2⟩).2⟩

/-- The factor of `n` stars of weight `c` falls as the chance grows. -/
lemma factor_antitone (p q c : ℚ) (n : ℕ) (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : (1 - q * c) ^ n ≤ (1 - p * c) ^ n := by
      apply _root_.pow_le_pow_left₀
      · nlinarith [pow_le_pow_left₀ hc0 hc1 n, mul_le_mul_of_nonneg_right hc1 hc0]
      · nlinarith [pow_le_pow_left₀ hc0 hc1 n, mul_le_mul_of_nonneg_right hc1 hc0]

/-- Products of nonnegative numbers are monotone. -/
lemma mul_pair (a b a' b' : ℚ) (ha : 0 ≤ a ∧ a ≤ a') (hb : 0 ≤ b ∧ b ≤ b') :
    0 ≤ a * b ∧ a * b ≤ a' * b' := by exact ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (by linarith)⟩

/-- The factor of the stars of weight `1` is a probability. -/
lemma factor_ten_unit (p : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ (1 - p) ^ n ∧ (1 - p) ^ n ≤ 1 := by exact ⟨(pow_unit _ n ⟨by linarith, by linarith⟩).1, (pow_unit _ n ⟨by linarith, by linarith⟩).2⟩

/-- The factor of the stars of weight `1` falls as the chance grows. -/
lemma factor_ten_pair (p q : ℚ) (n : ℕ) (hpq : p ≤ q) (h1 : q ≤ 1) :
    0 ≤ (1 - q) ^ n ∧ (1 - q) ^ n ≤ (1 - p) ^ n := by
      refine ⟨?_, ?_⟩
      · positivity
      · gcongr

/-- The factor of the stars of weight `3/5` is a probability. -/
lemma factor_six_unit (p : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ (1 - p * (3 / 5)) ^ n ∧ (1 - p * (3 / 5)) ^ n ≤ 1 := by exact ⟨(factor_unit p _ n h0 h1 (by linarith) (by linarith)).1, (factor_unit p _ n h0 h1 (by linarith) (by linarith)).2⟩

/-- The factor of the stars of weight `3/5` falls as the chance grows. -/
lemma factor_six_pair (p q : ℚ) (n : ℕ) (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) :
    0 ≤ (1 - q * (3 / 5)) ^ n ∧ (1 - q * (3 / 5)) ^ n ≤ (1 - p * (3 / 5)) ^ n := by exact ⟨(factor_unit q _ n (by linarith) h1 (by linarith) (by linarith)).1, factor_antitone p q _ n h0 hpq h1 (by linarith) (by linarith)⟩

/-- The factor of the stars of weight `1/2` is a probability. -/
lemma factor_five_unit (p : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ (1 - p * (1 / 2)) ^ n ∧ (1 - p * (1 / 2)) ^ n ≤ 1 := by exact ⟨(factor_unit p _ n h0 h1 (by linarith) (by linarith)).1, (factor_unit p _ n h0 h1 (by linarith) (by linarith)).2⟩

/-- The factor of the stars of weight `1/2` falls as the chance grows. -/
lemma factor_five_pair (p q : ℚ) (n : ℕ) (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) :
    0 ≤ (1 - q * (1 / 2)) ^ n ∧ (1 - q * (1 / 2)) ^ n ≤ (1 - p * (1 / 2)) ^ n := by exact ⟨(factor_unit q _ n (by linarith) h1 (by linarith) (by linarith)).1, factor_antitone p q _ n h0 hpq h1 (by linarith) (by linarith)⟩

/-- The factor of the stars of weight `1/10` is a probability. -/
lemma factor_one_unit (p : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ (1 - p * (1 / 10)) ^ n ∧ (1 - p * (1 / 10)) ^ n ≤ 1 := by exact ⟨(factor_unit p _ n h0 h1 (by linarith) (by linarith)).1, (factor_unit p _ n h0 h1 (by linarith) (by linarith)).2⟩

/-- The factor of the stars of weight `1/10` falls as the chance grows. -/
lemma factor_one_pair (p q : ℚ) (n : ℕ) (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) :
    0 ≤ (1 - q * (1 / 10)) ^ n ∧ (1 - q * (1 / 10)) ^ n ≤ (1 - p * (1 / 10)) ^ n := by exact ⟨(factor_unit q _ n (by linarith) h1 (by linarith) (by linarith)).1, factor_antitone p q _ n h0 hpq h1 (by linarith) (by linarith)⟩

/-- `x` is a probability. -/
def IsProb (x : ℚ) : Prop := 0 ≤ x ∧ x ≤ 1

/-- `x` is nonnegative and at most `y`. -/
def Below (x y : ℚ) : Prop := 0 ≤ x ∧ x ≤ y

/-- Products of probabilities are probabilities. -/
lemma isProb_mul (x y : ℚ) (hx : IsProb x) (hy : IsProb y) : IsProb (x * y) := by
  (
    unfold IsProb
    exact ⟨(mul_unit x y ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩).1, (mul_unit x y ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩).2⟩
  )

/-- The complement of a probability is a probability. -/
lemma isProb_one_sub (x : ℚ) (hx : IsProb x) : IsProb (1 - x) := by simp_all [IsProb]

/-- `Below` is compatible with products. -/
lemma below_mul (x y x' y' : ℚ) (hx : Below x x') (hy : Below y y') : Below (x * y) (x' * y') := by
  (
    unfold Below
    exact ⟨(mul_pair x y x' y' ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩).1, (mul_pair x y x' y' ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩).2⟩
  )

/-- The factor of `n` stars of weight `1` is a probability. -/
lemma isProb_ten (p : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProb ((1 - p) ^ n) := by
  (
    unfold IsProb
    exact ⟨(factor_ten_unit p n h0 h1).1, (factor_ten_unit p n h0 h1).2⟩
  )

/-- The factor of `n` stars of weight `1` falls as the chance grows. -/
lemma below_ten (p q : ℚ) (n : ℕ) (hpq : p ≤ q) (h1 : q ≤ 1) :
    Below ((1 - q) ^ n) ((1 - p) ^ n) := by
      (
        unfold Below
        exact ⟨(factor_ten_pair p q n hpq h1).1, (factor_ten_pair p q n hpq h1).2⟩
      )

/-- The factor of `n` stars of weight `3/5` is a probability. -/
lemma isProb_six (p : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProb ((1 - p * (3 / 5)) ^ n) := by exact isProb_ten _ n (by linarith) (by linarith)

/-- The factor of `n` stars of weight `3/5` falls as the chance grows. -/
lemma below_six (p q : ℚ) (n : ℕ) (hpq : p ≤ q) (h1 : q ≤ 1) :
    Below ((1 - q * (3 / 5)) ^ n) ((1 - p * (3 / 5)) ^ n) := by
      apply LegacyOfStars.GalacticPrior.factor_ten_pair
      · aesop (add safe LegacyOfStars.GalacticPrior.factor_ten_pair)
      · linarith

/-- The factor of `n` stars of weight `1/2` is a probability. -/
lemma isProb_five (p : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProb ((1 - p * (1 / 2)) ^ n) := by exact isProb_ten _ n (by linarith) (by linarith)

/-- The factor of `n` stars of weight `1/2` falls as the chance grows. -/
lemma below_five (p q : ℚ) (n : ℕ) (hpq : p ≤ q) (h1 : q ≤ 1) :
    Below ((1 - q * (1 / 2)) ^ n) ((1 - p * (1 / 2)) ^ n) := by
      apply LegacyOfStars.GalacticPrior.factor_ten_pair
      · aesop (add safe LegacyOfStars.GalacticPrior.factor_ten_pair)
      · linarith

/-- The factor of `n` stars of weight `1/10` is a probability. -/
lemma isProb_one (p : ℚ) (n : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProb ((1 - p * (1 / 10)) ^ n) := by exact isProb_ten _ n (by linarith) (by linarith)

/-- The factor of `n` stars of weight `1/10` falls as the chance grows. -/
lemma below_one (p q : ℚ) (n : ℕ) (hpq : p ≤ q) (h1 : q ≤ 1) :
    Below ((1 - q * (1 / 10)) ^ n) ((1 - p * (1 / 10)) ^ n) := by
      apply LegacyOfStars.GalacticPrior.factor_ten_pair
      · aesop (add safe LegacyOfStars.GalacticPrior.factor_ten_pair)
      · linarith

/-- `probNoETI` is a probability if its four factors are. -/
lemma isProb_probNoETI_of (p : ℚ) (s : CatalogStratum) (a : IsProb ((1 - p) ^ s.n10))
    (b : IsProb ((1 - p * (3 / 5)) ^ s.n06)) (c : IsProb ((1 - p * (1 / 2)) ^ s.n05))
    (d : IsProb ((1 - p * (1 / 10)) ^ s.n01)) : IsProb (probNoETI p s) := by
      apply isProb_mul
      · exact isProb_mul ((1 - p) ^ s.n10 * (1 - p * (3 / 5)) ^ s.n06) ((1 - p * (1 / 2)) ^ s.n05) (isProb_mul ((1 - p) ^ s.n10) ((1 - p * (3 / 5)) ^ s.n06) a b) c
      · aesop (add safe isProb_mul)

/-- `probNoETI` falls if its four factors do. -/
lemma below_probNoETI_of (p q : ℚ) (s : CatalogStratum)
    (a : Below ((1 - q) ^ s.n10) ((1 - p) ^ s.n10))
    (b : Below ((1 - q * (3 / 5)) ^ s.n06) ((1 - p * (3 / 5)) ^ s.n06))
    (c : Below ((1 - q * (1 / 2)) ^ s.n05) ((1 - p * (1 / 2)) ^ s.n05))
    (d : Below ((1 - q * (1 / 10)) ^ s.n01) ((1 - p * (1 / 10)) ^ s.n01)) :
    Below (probNoETI q s) (probNoETI p s) := by
      have := @below_mul
      have hg0 : probNoETI p s = (1 - p) ^ s.n10 * (1 - p * (3 / 5)) ^ s.n06 * (1 - p * (1 / 2)) ^ s.n05 * (1 - p * (1 / 10)) ^ s.n01 := by rfl
      rw [hg0]
      exact below_mul ((1 - q) ^ s.n10 * (1 - q * (3 / 5)) ^ s.n06 * (1 - q * (1 / 2)) ^ s.n05) ((1 - q * (1 / 10)) ^ s.n01) ((1 - p) ^ s.n10 * (1 - p * (3 / 5)) ^ s.n06 * (1 - p * (1 / 2)) ^ s.n05) ((1 - p * (1 / 10)) ^ s.n01) (this ((1 - q) ^ s.n10 * (1 - q * (3 / 5)) ^ s.n06) ((1 - q * (1 / 2)) ^ s.n05) ((1 - p) ^ s.n10 * (1 - p * (3 / 5)) ^ s.n06) ((1 - p * (1 / 2)) ^ s.n05) (this ((1 - q) ^ s.n10) ((1 - q * (3 / 5)) ^ s.n06) ((1 - p) ^ s.n10) ((1 - p * (3 / 5)) ^ s.n06) a b) c) d

/-- `probNoETI` is a probability, in terms of `IsProb`. -/
lemma isProb_probNoETI (p : ℚ) (s : CatalogStratum) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProb (probNoETI p s) := by exact isProb_probNoETI_of p s (isProb_ten p _ h0 h1) (isProb_ten _ _ (by linarith) (by linarith)) (isProb_ten _ _ (by linarith) (by linarith)) (isProb_ten _ _ (by linarith) (by linarith))

/-- `probNoETI` falls as the chance grows, in terms of `Below`. -/
lemma below_probNoETI (p q : ℚ) (s : CatalogStratum) (hpq : p ≤ q) (h1 : q ≤ 1) :
    Below (probNoETI q s) (probNoETI p s) := by exact below_probNoETI_of p q s (below_ten p q _ hpq h1) (below_ten _ _ _ (by linarith) (by linarith)) (below_ten _ _ _ (by linarith) (by linarith)) (below_ten _ _ _ (by linarith) (by linarith))

/-- `probExistsETI` is a probability, in terms of `IsProb`. -/
lemma isProb_probExistsETI (p : ℚ) (s : CatalogStratum) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProb (probExistsETI p s) := by exact isProb_one_sub _ (isProb_probNoETI p s h0 h1)

/-- For a chance `p` in `[0, 1]`, `probNoETI` is a probability. -/
theorem probNoETI_bounds (p : ℚ) (s : CatalogStratum) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ probNoETI p s ∧ probNoETI p s ≤ 1 := by apply isProb_probNoETI <;> assumption

/-- The complement of a probability is a probability. -/
lemma one_sub_unit (x : ℚ) (h : 0 ≤ x ∧ x ≤ 1) : 0 ≤ 1 - x ∧ 1 - x ≤ 1 := by exact ⟨by linarith, by linarith⟩

/-- For a chance `p` in `[0, 1]`, `probExistsETI` is a probability. -/
theorem probExistsETI_bounds (p : ℚ) (s : CatalogStratum) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ probExistsETI p s ∧ probExistsETI p s ≤ 1 := by apply isProb_probExistsETI <;> assumption

/-- For chances `p ≤ q ≤ 1`, `probNoETI` is nonnegative at `q` and at most its value at `p`. -/
lemma probNoETI_pair (p q : ℚ) (s : CatalogStratum) (hpq : p ≤ q) (h1 : q ≤ 1) :
    0 ≤ probNoETI q s ∧ probNoETI q s ≤ probNoETI p s := by apply below_probNoETI <;> assumption

/-- A larger base chance makes an empty sky at most as likely. -/
lemma probNoETI_antitone (p q : ℚ) (s : CatalogStratum) (hpq : p ≤ q)
    (h1 : q ≤ 1) : probNoETI q s ≤ probNoETI p s := by exact (probNoETI_pair p q s hpq h1).2

/-- A larger base chance makes a civilization at least as likely. -/
theorem probExistsETI_mono (p q : ℚ) (s : CatalogStratum) (hpq : p ≤ q)
    (h1 : q ≤ 1) : probExistsETI p s ≤ probExistsETI q s := by
      (
        unfold LegacyOfStars.GalacticPrior.probExistsETI
        have h11 := LegacyOfStars.GalacticPrior.probNoETI_antitone p q s hpq h1
        linarith
      )

/-- 8 catalog stars within 10 light-years, all of positive weight (`data/star_catalog.json`). -/
theorem stratum10LY_total : totalStars stratum10LY = 8 ∧ habitableStars stratum10LY = 8 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

/-- Weight sum `47/10` and `188/125 = 1.504` expected civilizations within 10 light-years
(`data/star_catalog.json`, `BASE_CIV_CHANCE`). -/
theorem stratum10LY_expected :
    weightSum stratum10LY = 47 / 10 ∧ expectedCivs baseCivChance stratum10LY = 188 / 125 := by
      refine ⟨?_, ?_⟩
      · (simp only [weightSum, stratum10LY]; ring1)
      · ((try simp only); decide +kernel)

/-- Within 10 light-years the engine rolls at least one civilization with probability above `81 %`
(`data/star_catalog.json`, `BASE_CIV_CHANCE`). -/
theorem stratum10LY_eti_gt_81_pct : probExistsETI (8 / 25) stratum10LY > 81 / 100 := by
  try simp only
  decide +kernel

/-- Within 10 light-years the engine rolls at least one living civilization with probability above
`75 %` (`data/star_catalog.json`, `EXTINCT_AT_CREATION_CHANCE`). -/
theorem stratum10LY_living_eti_gt_75_pct : probExistsETI (34 / 125) stratum10LY > 3 / 4 := by
  try simp only
  decide +kernel

/-- 49 catalog stars within 20 light-years, 48 of them of positive weight
(`data/star_catalog.json`). -/
theorem stratum20LY_total :
    totalStars stratum20LY = 49 ∧ habitableStars stratum20LY = 48 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- Weight sum `329/10` and `1316/125 = 10.528` expected civilizations within 20 light-years
(`data/star_catalog.json`, `BASE_CIV_CHANCE`). -/
theorem stratum20LY_expected :
    weightSum stratum20LY = 329 / 10 ∧ expectedCivs baseCivChance stratum20LY = 1316 / 125 := by
  refine ⟨?_, ?_⟩
  · (simp only [weightSum, stratum20LY]; ring1)
  · ((try simp only); decide +kernel)

/-- An empty sky within 20 light-years has probability below `10⁻⁵`
(`data/star_catalog.json`, `BASE_CIV_CHANCE`). -/
theorem stratum20LY_no_eti_lt : probNoETI (8 / 25) stratum20LY < 1 / 10 ^ 5 := by
  simp only [probNoETI, stratum20LY]
  linarith

/-- Within 20 light-years the engine rolls at least one civilization with probability above
`1 - 10⁻⁵` (`data/star_catalog.json`, `BASE_CIV_CHANCE`). -/
theorem stratum20LY_eti_near_certain :
    probExistsETI (8 / 25) stratum20LY > 1 - 1 / 10 ^ 5 := by
      try simp only
      decide +kernel

/-- 85 catalog stars within 60 light-years, 81 of them of positive weight
(`data/star_catalog.json`). -/
theorem stratum60LY_total :
    totalStars stratum60LY = 85 ∧ habitableStars stratum60LY = 81 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- Weight sum `571/10` and `2284/125 = 18.272` expected civilizations within 60 light-years
(`data/star_catalog.json`, `BASE_CIV_CHANCE`). -/
theorem stratum60LY_expected :
    weightSum stratum60LY = 571 / 10 ∧ expectedCivs baseCivChance stratum60LY = 2284 / 125 := by
  refine ⟨?_, ?_⟩
  · (simp only [weightSum, stratum60LY]; ring1)
  · ((try simp only); decide +kernel)

/-- **Nine nines within 60 light-years.** At `BASE_CIV_CHANCE = 0.32` an empty sky over the 85
catalog stars within 60 light-years has probability below `10⁻⁹`, so the engine rolls at least one
civilization with probability above `99.9999999 %`. The distance prior is exactly `1` on this
stratum (`data/star_catalog.json`, `src/legacy_of_stars_v3.py:182,231-247`). -/
theorem stratum60LY_eti_exceeds_nine_nines :
    probNoETI (8 / 25) stratum60LY < 1 / 10 ^ 9 ∧
      probExistsETI (8 / 25) stratum60LY > 1 - 1 / 10 ^ 9 := by
        refine ⟨?_, ?_⟩
        · (simp only [probNoETI, stratum60LY]; linarith)
        · ((try simp only); decide +kernel)

/-- **Seven nines for a living civilization in 1977.** With `EXTINCT_AT_CREATION_CHANCE = 0.15`
the engine starts with at least one civilization that is not extinct within 60 light-years with
probability above `99.99999 %` (`data/star_catalog.json`,
`src/legacy_of_stars_v3.py:182,190,231-247`). -/
theorem stratum60LY_living_eti_1977_exceeds_seven_nines :
    probNoETI (34 / 125) stratum60LY < 1 / 10 ^ 7 ∧
      probExistsETI (34 / 125) stratum60LY > 1 - 1 / 10 ^ 7 := by
        refine ⟨?_, ?_⟩
        · (simp only [probNoETI, stratum60LY]; linarith)
        · ((try simp only); decide +kernel)

/-- The full catalog has 94 stars, 88 of them of positive weight (`data/star_catalog.json`). -/
theorem stratum160LY_counts :
    totalStars stratum160LY = 94 ∧ habitableStars stratum160LY = 88 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-! ## Far-band distance prior -/

/-- `distance_prior` (`src/legacy_of_stars_v3.py:231-247`): `1` up to 60 light-years, `7/20` from
160 light-years on, and linear in the logarithm of the distance in between. The denominator
`Real.log 160 - Real.log 60` is strictly positive (`> 0`, see `log_ramp_width_pos`), hence nonzero,
so Mathlib's convention `x / 0 = 0` for division by zero, including `0 / 0 = 0`, never applies. -/
noncomputable def distancePrior (d : ℝ) : ℝ :=
  if d ≤ 60 then 1
  else if 160 ≤ d then 7 / 20
  else 1 + ((Real.log d - Real.log 60) / (Real.log 160 - Real.log 60)) * (7 / 20 - 1)

/-- The prior is exactly `1` within 60 light-years (`src/legacy_of_stars_v3.py:231-247`). -/
theorem distancePrior_near_eq_one (d : ℝ) (h : d ≤ 60) : distancePrior d = 1 := by simp_all [distancePrior]

/-- The prior is exactly `7/20` from 160 light-years on (`src/legacy_of_stars_v3.py:231-247`). -/
theorem distancePrior_far_eq (d : ℝ) (h : 160 ≤ d) : distancePrior d = 7 / 20 := by grind [distancePrior]

/-- The two ends of the ramp have different logarithms. -/
lemma log_sixty_lt : Real.log 60 < Real.log 160 := by exact Real.log_lt_log (by linarith) (by linarith)

/-- The logarithmic ramp has a positive width. -/
lemma log_ramp_width_pos : 0 < Real.log 160 - Real.log 60 := by exact sub_pos_of_lt log_sixty_lt

/-- The logarithm is at least `log 60` from 60 light-years on. -/
lemma log_sub_nonneg (d : ℝ) (h : 60 ≤ d) : 0 ≤ Real.log d - Real.log 60 := by exact sub_nonneg_of_le (Real.log_le_log (by linarith) h)

/-- The logarithm is monotone, shifted by `log 60`. -/
lemma log_sub_mono (d₁ d₂ : ℝ) (h0 : 0 < d₁) (h : d₁ ≤ d₂) :
    Real.log d₁ - Real.log 60 ≤ Real.log d₂ - Real.log 60 := by exact sub_le_sub_right (Real.log_le_log h0 h) _

/-- Between 60 and 160 light-years the ramp parameter lies in `[0, 1]`. -/
lemma ramp_param_bounds (d : ℝ) (h1 : 60 ≤ d) (h2 : d ≤ 160) :
    0 ≤ (Real.log d - Real.log 60) / (Real.log 160 - Real.log 60) ∧
      (Real.log d - Real.log 60) / (Real.log 160 - Real.log 60) ≤ 1 := by exact ⟨div_nonneg (log_sub_nonneg d h1) (log_sub_nonneg _ (by linarith)), div_le_one_of_le₀ (log_sub_mono d _ (by linarith) h2) (log_sub_nonneg _ (by linarith))⟩

/-- The ramp parameter grows with the distance. -/
lemma ramp_param_mono (d₁ d₂ : ℝ) (h0 : 0 < d₁) (h : d₁ ≤ d₂) :
    (Real.log d₁ - Real.log 60) / (Real.log 160 - Real.log 60) ≤
      (Real.log d₂ - Real.log 60) / (Real.log 160 - Real.log 60) := by exact div_le_div_of_nonneg_right (log_sub_mono d₁ d₂ h0 h) (log_sub_nonneg _ (by linarith))

/-- The logarithmic ramp between 60 and 160 light-years. -/
lemma distancePrior_ramp_eq (d : ℝ) (h1 : 60 < d) (h2 : d < 160) :
    distancePrior d =
      1 - 13 / 20 * ((Real.log d - Real.log 60) / (Real.log 160 - Real.log 60)) := by grind [distancePrior]

/-- A value on the ramp with parameter in `[0, 1]` lies between `7/20` and `1`. -/
lemma ramp_value_bounds (x t : ℝ) (hx : x = 1 - 13 / 20 * t) (ht : 0 ≤ t ∧ t ≤ 1) :
    7 / 20 ≤ x ∧ x ≤ 1 := by
      refine ⟨?_, ?_⟩
      · subst hx
        obtain ⟨hta, htb⟩ := ht
        (have key0 : t ≤ (1 : ℝ) := le_of_eq_of_le (by ring1) (le_of_le_of_eq htb (by ring1)); have goal' : (7 / 20 : ℝ) ≤ (1 : ℝ) + (-13 / 20 : ℝ) * t := (by linarith only [key0, show (0 : ℝ) ≤ t by positivity]); exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1)))
      · subst hx
        obtain ⟨hta, htb⟩ := ht
        (have goal' : (1 : ℝ) + (-13 / 20 : ℝ) * t ≤ (1 : ℝ) := (by linarith only [show (0 : ℝ) ≤ t by positivity]); exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1)))

/-- Values on the ramp fall as the parameter grows. -/
lemma ramp_value_antitone (x y s t : ℝ) (hx : x = 1 - 13 / 20 * s) (hy : y = 1 - 13 / 20 * t)
    (h : s ≤ t) : y ≤ x := by exact le_of_le_of_eq (le_of_eq_of_le hy (sub_le_sub_left (mul_le_mul_of_nonneg_left h (by positivity)) 1)) (Eq.symm hx)

/-- The prior on the ramp lies between `7/20` and `1`. -/
lemma distancePrior_ramp_bounds (d : ℝ) (h1 : 60 < d) (h2 : d < 160) :
    7 / 20 ≤ distancePrior d ∧ distancePrior d ≤ 1 := by exact ⟨(ramp_value_bounds _ _ (distancePrior_ramp_eq d h1 h2) ⟨(ramp_param_bounds d (by linarith) (by linarith)).1, (ramp_param_bounds d (by linarith) (by linarith)).2⟩).1, (ramp_value_bounds _ _ (distancePrior_ramp_eq d h1 h2) ⟨(ramp_param_bounds d (by linarith) (by linarith)).1, (ramp_param_bounds d (by linarith) (by linarith)).2⟩).2⟩

/-- The prior does not increase on the ramp. -/
lemma distancePrior_ramp_antitone (d₁ d₂ : ℝ) (h1 : 60 < d₁) (h : d₁ ≤ d₂) (h2 : d₂ < 160) :
    distancePrior d₂ ≤ distancePrior d₁ := by exact ramp_value_antitone _ _ _ _ (distancePrior_ramp_eq d₁ h1 (by linarith)) (distancePrior_ramp_eq d₂ (by linarith) h2) (ramp_param_mono d₁ d₂ (by linarith) h)

/-- The bounds within 60 light-years. -/
lemma distancePrior_bounds_near (d : ℝ) (h : d ≤ 60) :
    7 / 20 ≤ distancePrior d ∧ distancePrior d ≤ 1 := by
      refine ⟨?_, ?_⟩
      · linarith [distancePrior_near_eq_one d h]
      · linarith [distancePrior_near_eq_one d h]

/-- The bounds from 160 light-years on. -/
lemma distancePrior_bounds_far (d : ℝ) (h : 160 ≤ d) :
    7 / 20 ≤ distancePrior d ∧ distancePrior d ≤ 1 := by
      refine ⟨?_, ?_⟩
      · linarith [distancePrior_far_eq d h]
      · linarith [distancePrior_far_eq d h]

/-- A distance lies in the near field, on the ramp or in the far field. -/
lemma distance_cases (d : ℝ) : d ≤ 60 ∨ (60 < d ∧ d < 160) ∨ 160 ≤ d := by grind (splits := 4) (ematch := 3)

/-- The prior always lies between `7/20` and `1` (`src/legacy_of_stars_v3.py:231-247`). -/
theorem distancePrior_bounds (d : ℝ) : 7 / 20 ≤ distancePrior d ∧ distancePrior d ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have := @distancePrior_bounds_near
    have := @distancePrior_bounds_far
    have := @distancePrior_ramp_bounds
    (have hc0 := this d; grind)
  · grind [distancePrior, distancePrior_bounds_far, distancePrior_bounds_near, distancePrior_ramp_bounds]

/-- No increase from a distance in the near field. -/
lemma distancePrior_antitone_near (d₁ d₂ : ℝ) (h : d₁ ≤ 60) :
    distancePrior d₂ ≤ distancePrior d₁ := by
      have h_inst := distancePrior_near_eq_one d₁ h
      simp only [h_inst]
      simp only [distancePrior_bounds]

/-- No increase towards a distance in the far field. -/
lemma distancePrior_antitone_far (d₁ d₂ : ℝ) (h : 160 ≤ d₂) :
    distancePrior d₂ ≤ distancePrior d₁ := by
      rw [distancePrior_far_eq]
      · simp only [distancePrior_bounds]
      · linarith [distancePrior_far_eq d₂ h]

/-- Two distances: the first is near, the second is far, or both lie on the ramp. -/
lemma distance_pair_cases (d₁ d₂ : ℝ) : d₁ ≤ 60 ∨ 160 ≤ d₂ ∨ (60 < d₁ ∧ d₂ < 160) := by grind (splits := 4) (ematch := 3)

/-- No increase between two distances on the ramp. -/
lemma distancePrior_antitone_ramp (d₁ d₂ : ℝ) (h : d₁ ≤ d₂) (hr : 60 < d₁ ∧ d₂ < 160) :
    distancePrior d₂ ≤ distancePrior d₁ := by exact distancePrior_ramp_antitone d₁ d₂ hr.1 h hr.2

/-- To compare the prior at two distances it is enough to treat the three cases. -/
lemma distancePrior_antitone_of (d₁ d₂ : ℝ)
    (near : d₁ ≤ 60 → distancePrior d₂ ≤ distancePrior d₁)
    (far : 160 ≤ d₂ → distancePrior d₂ ≤ distancePrior d₁)
    (ramp : 60 < d₁ ∧ d₂ < 160 → distancePrior d₂ ≤ distancePrior d₁) :
    distancePrior d₂ ≤ distancePrior d₁ := by
      have := @LegacyOfStars.GalacticPrior.distance_pair_cases
      have hc0 := this d₁ d₂
      have hc1 := this d₂ d₁
      first | linarith | nlinarith | grind | (simp_all; done)

/-- The prior never increases with the distance, as the docstring of `distance_prior` promises
(`src/legacy_of_stars_v3.py:231-247`). -/
theorem distancePrior_antitone (d₁ d₂ : ℝ) (h : d₁ ≤ d₂) :
    distancePrior d₂ ≤ distancePrior d₁ := by exact distancePrior_antitone_of d₁ d₂ (distancePrior_antitone_near d₁ d₂) (distancePrior_antitone_far d₁ d₂) (distancePrior_antitone_ramp d₁ d₂ h)

/-- Chance of a civilization in the roll of the engine,
`BASE_CIV_CHANCE * habitability_weight * distance_prior` (`src/legacy_of_stars_v3.py:438`). -/
noncomputable def starCivChance (sc : SpectralClass) (lc : LuminosityClass) (d : ℝ) : ℝ :=
  (baseCivChance : ℝ) * (habitabilityWeight sc lc : ℝ) * distancePrior d

/-- Casts of rational products. -/
lemma cast_mul_mul_one (a b : ℚ) : (a : ℝ) * (b : ℝ) * 1 = ((a * b : ℚ) : ℝ) := by simp only [Rat.cast_mul, mul_one]

/-- Within 60 light-years the distance prior drops out of the roll. -/
lemma starCivChance_near_one (sc : SpectralClass) (lc : LuminosityClass) (d : ℝ) (h : d ≤ 60) :
    starCivChance sc lc d = (baseCivChance : ℝ) * (habitabilityWeight sc lc : ℝ) * 1 := by cases lc <;> first | rfl | decide | (norm_num [LegacyOfStars.GalacticPrior.starCivChance, LegacyOfStars.GalacticPrior.baseCivChance, LegacyOfStars.GalacticPrior.habitabilityWeight, LegacyOfStars.GalacticPrior.distancePrior, LegacyOfStars.GalacticPrior.classWeight] at *; done) | (simp_all [LegacyOfStars.GalacticPrior.starCivChance, LegacyOfStars.GalacticPrior.baseCivChance, LegacyOfStars.GalacticPrior.habitabilityWeight, LegacyOfStars.GalacticPrior.distancePrior, LegacyOfStars.GalacticPrior.classWeight]; done) | grind [LegacyOfStars.GalacticPrior.starCivChance, LegacyOfStars.GalacticPrior.baseCivChance, LegacyOfStars.GalacticPrior.habitabilityWeight, LegacyOfStars.GalacticPrior.distancePrior, LegacyOfStars.GalacticPrior.classWeight]

/-- Within 60 light-years the roll of the engine has chance `p * weight`, the factor used in
`probNoETI` (`src/legacy_of_stars_v3.py:438`). -/
theorem starCivChance_near (sc : SpectralClass) (lc : LuminosityClass) (d : ℝ) (h : d ≤ 60) :
    starCivChance sc lc d = ((baseCivChance * habitabilityWeight sc lc : ℚ) : ℝ) := by
      rw [starCivChance_near_one]
      · apply cast_mul_mul_one
      · linarith [starCivChance_near_one sc lc d h]

/-! ## Independent stars in an unbounded volume -/

/-- Probability of at least one civilization among `M` independent stars of common chance `ε`. -/
noncomputable def cosmicETIProb (ε : ℝ) (M : ℕ) : ℝ := 1 - (1 - ε) ^ M

/-- `cosmicETIProb` is a probability. -/
theorem cosmicETIProb_bounds (ε : ℝ) (M : ℕ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    0 ≤ cosmicETIProb ε M ∧ cosmicETIProb ε M ≤ 1 := by
      refine ⟨?_, ?_⟩
      · apply sub_nonneg_of_le <;> (try assumption) <;> (apply pow_le_one₀ <;> linarith)
      · simp_all [cosmicETIProb]

/-- More stars make an empty sky at most as likely. -/
lemma one_sub_pow_antitone (ε : ℝ) (M₁ M₂ : ℕ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (h : M₁ ≤ M₂) :
    (1 - ε) ^ M₂ ≤ (1 - ε) ^ M₁ := by exact pow_le_pow_of_le_one (by linarith) (by linarith) h

/-- More stars make a civilization at least as likely. -/
theorem cosmicETIProb_mono_stars (ε : ℝ) (M₁ M₂ : ℕ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (h : M₁ ≤ M₂) :
    cosmicETIProb ε M₁ ≤ cosmicETIProb ε M₂ := by
      apply sub_le_sub_left
      apply one_sub_pow_antitone <;> assumption

/-- The exponential bound as a power. -/
lemma exp_neg_pow (ε : ℝ) (M : ℕ) : Real.exp (-ε) ^ M = Real.exp (-ε * (M : ℝ)) := by simp only [Real.exp_nat_mul, mul_comm]

/-- Powers of `1 - ε` are at most powers of `exp (-ε)`. -/
lemma one_sub_pow_le_exp_pow (ε : ℝ) (M : ℕ) (h1 : ε ≤ 1) :
    (1 - ε) ^ M ≤ Real.exp (-ε) ^ M := by
      have := @Real.one_sub_le_exp_neg
      aesop (add safe pow_le_pow_left₀)

/-- An empty sky over `M` stars is at most as likely as `exp (-ε M)`. -/
lemma one_sub_pow_le_exp (ε : ℝ) (M : ℕ) (h1 : ε ≤ 1) :
    (1 - ε) ^ M ≤ Real.exp (-ε * (M : ℝ)) := by linarith [exp_neg_pow ε M, one_sub_pow_le_exp_pow ε M h1]

/-- Explicit rate: a civilization exists with probability at least `1 - exp (-ε M)`. -/
theorem cosmicETIProb_exp_lower_bound (ε : ℝ) (M : ℕ) (h1 : ε ≤ 1) :
    1 - Real.exp (-ε * (M : ℝ)) ≤ cosmicETIProb ε M := by
      have := @one_sub_pow_le_exp
      simp only [cosmicETIProb] at *
      have hc0 := this ε M h1
      linarith

/-- The probability of an empty sky tends to `0`. -/
lemma one_sub_pow_tendsto_zero (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    Filter.Tendsto (fun M : ℕ => (1 - ε) ^ M) Filter.atTop (nhds 0) := by exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- One minus the probability of an empty sky tends to `1 - 0`. -/
lemma one_sub_one_sub_pow_tendsto (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    Filter.Tendsto (fun M : ℕ => 1 - (1 - ε) ^ M) Filter.atTop (nhds (1 - 0)) := by
      exact show Filter.Tendsto (fun (n : ℕ) => (1 - (1 - ε) ^ n : ℝ)) (Filter.atTop : Filter ℕ) (nhds (1 - 0 : ℝ)) from Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 - ε) (by linarith))

/-- **Any positive rate suffices.** However small the common chance `ε > 0` of a civilization per
star is, the probability of at least one civilization tends to `1` as the number of independent
stars grows. This is the general law behind the roll in `src/legacy_of_stars_v3.py:438`, free of
the game constants. -/
theorem cosmic_eti_tendsto_one_for_any_positive_rate (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    Filter.Tendsto (cosmicETIProb ε) Filter.atTop (nhds 1) := by
      have h_inst := LegacyOfStars.GalacticPrior.one_sub_pow_tendsto_zero ε h0 h1
      have h_inst1 := LegacyOfStars.GalacticPrior.one_sub_one_sub_pow_tendsto ε h0 h1
      aesop (add safe LegacyOfStars.GalacticPrior.one_sub_one_sub_pow_tendsto)

/-- Binomial likelihood factor of the rate `ε` for `k` inhabited stars among `M + 1`. -/
noncomputable def likelihood (ε : ℝ) (M k : ℕ) : ℝ := ε ^ k * (1 - ε) ^ (M + 1 - k)

/-- Empirical rate for `k` inhabited stars among `M + 1`. -/
noncomputable def empiricalRate (M k : ℕ) : ℝ := (k : ℝ) / ((M : ℝ) + 1)

/-- The empirical rate of at least one inhabited star is positive. -/
lemma empiricalRate_pos (M k : ℕ) (hk : 1 ≤ k) : 0 < empiricalRate M k := by
  (
    unfold empiricalRate
    positivity
  )

/-- The bound `k ≤ M + 1` over the reals. -/
lemma cast_le_add_one (M k : ℕ) (hkM : k ≤ M + 1) : (k : ℝ) ≤ (M : ℝ) + 1 := by norm_cast at *

/-- The bound `k < M + 1` over the reals. -/
lemma cast_lt_add_one (M k : ℕ) (hkM : k < M + 1) : (k : ℝ) < (M : ℝ) + 1 := by norm_cast at *

/-- The number of stars is positive. -/
lemma cast_add_one_pos (M : ℕ) : 0 < (M : ℝ) + 1 := by exact by linarith

/-- The empirical rate is at most `1`. -/
lemma empiricalRate_le_one (M k : ℕ) (hkM : k ≤ M + 1) : empiricalRate M k ≤ 1 := by exact div_le_one_of_le₀ (cast_le_add_one M k hkM) (by linarith)

/-- A quotient below `1`, spelled out. -/
lemma cast_div_lt_one (M k : ℕ) (hkM : k < M + 1) : (k : ℝ) / ((M : ℝ) + 1) < 1 := by
  rw [div_lt_one]
  · apply cast_lt_add_one <;> assumption
  · apply cast_add_one_pos

/-- The empirical rate is below `1` if some star is not inhabited. -/
lemma empiricalRate_lt_one (M k : ℕ) (hkM : k < M + 1) : empiricalRate M k < 1 := by exact cast_div_lt_one M k hkM

/-- The rate `0` has likelihood `0` as soon as one inhabited star is known. -/
lemma likelihood_zero (M k : ℕ) (hk : 1 ≤ k) : likelihood 0 M k = 0 := by
  simp only [likelihood] at *
  fun_induction Nat.sub (M + 1) k <;> simp_all

/-- If every star is inhabited, the empirical rate is `1`. -/
lemma empiricalRate_full (M : ℕ) : empiricalRate M (M + 1) = 1 := by grind [empiricalRate]

/-- If every star is inhabited, the rate `1` has likelihood `1`. -/
lemma likelihood_one_full (M : ℕ) : likelihood 1 M (M + 1) = 1 := by simp_all [likelihood]

/-- A rate strictly between `0` and `1` has positive likelihood. -/
lemma likelihood_pos (ε : ℝ) (M k : ℕ) (h0 : 0 < ε) (h1 : ε < 1) : 0 < likelihood ε M k := by exact mul_pos (pow_pos h0 k) (pow_pos (by linarith) _)

/-- Positive likelihood if every star is inhabited. -/
lemma likelihood_empiricalRate_pos_full (M k : ℕ) (h : k = M + 1) :
    0 < likelihood (empiricalRate M k) M k := by
      subst h
      rw [empiricalRate_full]
      simp [likelihood_one_full]

/-- Positive likelihood if some star is not inhabited. -/
lemma likelihood_empiricalRate_pos_lt (M k : ℕ) (hk : 1 ≤ k) (h : k < M + 1) :
    0 < likelihood (empiricalRate M k) M k := by exact likelihood_pos _ M k (empiricalRate_pos M k hk) (empiricalRate_lt_one M k h)

/-- Either every star is inhabited or some star is not. -/
lemma count_cases (M k : ℕ) (hkM : k ≤ M + 1) : k = M + 1 ∨ k < M + 1 := by omega

/-- For a positive likelihood it is enough to treat a full and an incomplete count. -/
lemma likelihood_empiricalRate_pos_of (M k : ℕ) (hkM : k ≤ M + 1)
    (full : k = M + 1 → 0 < likelihood (empiricalRate M k) M k)
    (lt : k < M + 1 → 0 < likelihood (empiricalRate M k) M k) :
    0 < likelihood (empiricalRate M k) M k := by
      have := @count_cases
      have hc0 := this M k hkM
      have hc1 := this k M
      grind

/-- The empirical rate has positive likelihood. -/
lemma likelihood_empiricalRate_pos (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M + 1) :
    0 < likelihood (empiricalRate M k) M k := by exact likelihood_empiricalRate_pos_of M k hkM (likelihood_empiricalRate_pos_full M k) (likelihood_empiricalRate_pos_lt M k hk)

/-- At the empirical rate the probability of a civilization tends to `1`. -/
lemma empiricalRate_tendsto (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M + 1) :
    Filter.Tendsto (cosmicETIProb (empiricalRate M k)) Filter.atTop (nhds 1) := by exact cosmic_eti_tendsto_one_for_any_positive_rate _ (empiricalRate_pos M k hk) (empiricalRate_le_one M k hkM)

/-- The Copernican statement in terms of `likelihood` and `empiricalRate`. -/
lemma copernican_named (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M + 1) :
    likelihood 0 M k = 0 ∧ 0 < likelihood (empiricalRate M k) M k ∧
      0 < empiricalRate M k ∧ empiricalRate M k ≤ 1 ∧
      Filter.Tendsto (cosmicETIProb (empiricalRate M k)) Filter.atTop (nhds 1) := by exact ⟨likelihood_zero M k hk, likelihood_empiricalRate_pos M k hk hkM, empiricalRate_pos M k hk, empiricalRate_le_one M k hkM, empiricalRate_tendsto M k hk hkM⟩

/-- **Earth excludes the rate zero.** If `k ≥ 1` of `M + 1` habitable stars are inhabited, with
Earth as the witness for `k ≥ 1`, then the likelihood factor `ε^k (1 - ε)^(M + 1 - k)` vanishes at
`ε = 0`. The empirical rate `k / (M + 1)` has positive likelihood, lies in `(0, 1]`, and at this
rate the probability of a civilization among further independent stars tends to `1`. The theorem
does not bound the true rate from below, and it does not correct for the fact that observers only
ever find themselves on inhabited planets. -/
theorem copernican_likelihood_excludes_zero (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M + 1) :
    (0 : ℝ) ^ k * (1 - 0) ^ (M + 1 - k) = 0 ∧
      0 < ((k : ℝ) / ((M : ℝ) + 1)) ^ k * (1 - (k : ℝ) / ((M : ℝ) + 1)) ^ (M + 1 - k) ∧
      0 < (k : ℝ) / ((M : ℝ) + 1) ∧ (k : ℝ) / ((M : ℝ) + 1) ≤ 1 ∧
      Filter.Tendsto (cosmicETIProb ((k : ℝ) / ((M : ℝ) + 1))) Filter.atTop (nhds 1) := by apply copernican_named <;> assumption

end LegacyOfStars.GalacticPrior
