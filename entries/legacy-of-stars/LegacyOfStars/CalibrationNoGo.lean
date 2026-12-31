-- SPDX-License-Identifier: MIT
import LegacyOfStars.Basic

/-!
# Why the T4 and T5 calibration targets were missed

Exact rational models of two calibration questions in `mikhashev/legacy-of-stars-2`.
All line numbers refer to commit `ca8b95e071474f017e67959f6aa3e09b6625dbfe`.

* **Part I (T4).** `scripts/calibrate_timelines.py --max-gen 60` reports `0/0` civilizations in
  the `60-160 LY` band. Discovery is nearest-first (`_next_catalog_entry`,
  `src/legacy_of_stars_v3.py:2639-2650`), the first star beyond 60 LY has catalog rank 86, and
  even the maximal discovery chance yields an expected 80.225 known stars at Generation 60.
* **Part II (T5).** The exact measure of the initial ages that cross a stage threshold within
  40 generations, and the coupled sky-change budget of `src/civ_timeline.py:48-82`.

**Scope.** The results of Part I bound *expected values*, not every single run. In Part II,
`expectedSkyChanges40` credits each living civilization with *at most one* stage advance per
window. The metric `sky_changes_per_40` (`scripts/auto_playtest.py:416,451`) counts every event,
and a young civilization can advance up to three times in 1,000 years. The last section computes
the expected number of advances and proves that the no-go bound does not carry over to it.
-/

namespace LegacyOfStars.CalibrationNoGo

/-! ## Part I: nearest-first discovery and the deep sky -/

/-- `ContactProgram.discovery_chance` (`src/legacy_of_stars_v3.py:2619-2622`):
`min(0.85, 0.10 + bonus)`. -/
def discoveryChance (bonus : ℚ) : ℚ := min (17 / 20) (1 / 10 + bonus)

/-- Expected new stars per generation in `discover_systems`
(`src/legacy_of_stars_v3.py:2683-2695`): one roll at `chance`, and a second one at `chance / 2`
exactly when `chance > 0.6`. -/
def expectedDiscoveriesPerGen (chance : ℚ) : ℚ :=
  if chance > 3 / 5 then chance + chance / 2 else chance

/-- Stars known at Generation 1 (`generate_star_systems`, `src/legacy_of_stars_v3.py:1209`). -/
def initialKnown : ℚ := 5

/-- Stars of `data/star_catalog.json` at distance at most 60 LY. -/
def nearStars : ℚ := 85

/-- One-based catalog rank of Beta Pictoris (63.4 LY), the first star beyond 60 LY. -/
def firstDeepSkyRank : ℚ := 86

/-- Expected known stars after `n` generation advances, for an arbitrary schedule `bonus` of
detection bonuses. Only the regular discovery rolls are modelled. Running out of stars within reach
is ignored, which can only raise the value. -/
def expectedKnown (bonus : ℕ → ℚ) (n : ℕ) : ℚ :=
  initialKnown + ∑ g ∈ Finset.range n, expectedDiscoveriesPerGen (discoveryChance (bonus g))

/-- Expected draws of the second roll over `G` generations if that roll draws from the newly
unlocked shell beyond 60 LY. -/
def expectedShellDraws (G chance : ℚ) : ℚ := G * (chance / 2)

/-- The discovery chance never exceeds its cap of 0.85. -/
theorem discoveryChance_le_cap (bonus : ℚ) : discoveryChance bonus ≤ 17 / 20 := by simp [discoveryChance]

/-- Without any detection bonus the chance is 0.10. -/
theorem discoveryChance_zero : discoveryChance 0 = 1 / 10 := by grind [discoveryChance]

/-- The cap is reached from a bonus of 0.75 on. -/
theorem discoveryChance_eq_cap (bonus : ℚ) (h : 3 / 4 ≤ bonus) :
    discoveryChance bonus = 17 / 20 := by grind [discoveryChance]

/-- At the cap, the two rolls yield 1.275 expected stars per generation. -/
theorem expectedDiscoveriesPerGen_cap : expectedDiscoveriesPerGen (17 / 20) = 51 / 40 := by grind [LegacyOfStars.CalibrationNoGo.expectedDiscoveriesPerGen]

/-- Every chance up to the cap yields at most 1.275 expected stars per generation. -/
theorem expectedDiscoveriesPerGen_le_of_le_cap (chance : ℚ) (h : chance ≤ 17 / 20) :
    expectedDiscoveriesPerGen chance ≤ 51 / 40 := by grind [expectedDiscoveriesPerGen]

/-- For every detection bonus, at most 1.275 stars are expected per generation. The model needs no
sign condition on the bonus. -/
theorem expectedDiscoveriesPerGen_le_max (bonus : ℚ) :
    expectedDiscoveriesPerGen (discoveryChance bonus) ≤ 51 / 40 := by exact expectedDiscoveriesPerGen_le_of_le_cap _ (discoveryChance_le_cap bonus)

/-- Below the two-roll threshold, the expected yield is the chance itself. -/
theorem expectedDiscoveriesPerGen_le_half (chance : ℚ) (h : chance ≤ 1 / 2) :
    expectedDiscoveriesPerGen chance ≤ 1 / 2 := by grind [expectedDiscoveriesPerGen]

/-- Before the first advance, exactly the initial stars are known. -/
theorem expectedKnown_zero (bonus : ℕ → ℚ) : expectedKnown bonus 0 = 5 := by
  simp only [expectedKnown]
  ring
  rfl

/-- Splits off the last term of a rational sum over a range. -/
theorem sum_range_split (f : ℕ → ℚ) (n : ℕ) :
    ∑ g ∈ Finset.range (n + 1), f g = ∑ g ∈ Finset.range n, f g + f n := by exact Finset.sum_range_succ f n

/-- One more advance adds the expected yield of that generation. -/
theorem expectedKnown_succ (bonus : ℕ → ℚ) (n : ℕ) :
    expectedKnown bonus (n + 1) =
      expectedKnown bonus n + expectedDiscoveriesPerGen (discoveryChance (bonus n)) := by
        have := @sum_range_split
        simp only [expectedKnown, expectedDiscoveriesPerGen, discoveryChance] at *
        have hc0 := this bonus n
        grind

/-- One advance adds at most 1.275 expected stars. -/
theorem expectedKnown_succ_le (bonus : ℕ → ℚ) (k : ℕ) :
    expectedKnown bonus (k + 1) ≤ expectedKnown bonus k + 51 / 40 := by
      rw [expectedKnown_succ]
      simp [expectedDiscoveriesPerGen_le_max]

/-- The linear budget grows by its slope. -/
theorem linear_budget_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * (51 / 40 : ℚ) = n * (51 / 40 : ℚ) + 51 / 40 := by rw [Nat.cast_succ] <;> ring

/-- The one-advance bound, counted from generation `m`. -/
theorem expectedKnown_add_succ_le (bonus : ℕ → ℚ) (m n : ℕ) :
    expectedKnown bonus (m + (n + 1)) ≤ expectedKnown bonus (m + n) + 51 / 40 := by exact expectedKnown_succ_le bonus _

/-- The induction step with the budget written as a sum. -/
theorem expectedKnown_add_step_sum (bonus : ℕ → ℚ) (m n : ℕ)
    (h : expectedKnown bonus (m + n) ≤ expectedKnown bonus m + n * (51 / 40 : ℚ)) :
    expectedKnown bonus (m + (n + 1)) ≤
      expectedKnown bonus m + (n * (51 / 40 : ℚ) + 51 / 40) := by
        (
          have h1 := expectedKnown_add_succ_le bonus m n
          linarith
        )

/-- One more advance raises the budget by at most 1.275 expected stars. -/
theorem expectedKnown_add_step (bonus : ℕ → ℚ) (m n : ℕ)
    (h : expectedKnown bonus (m + n) ≤ expectedKnown bonus m + n * (51 / 40 : ℚ)) :
    expectedKnown bonus (m + (n + 1)) ≤
      expectedKnown bonus m + ((n + 1 : ℕ) : ℚ) * (51 / 40 : ℚ) := by
        rw [linear_budget_succ]
        apply expectedKnown_add_step_sum <;> assumption

/-- From any generation on, `n` advances add at most `n * 51/40` expected stars. -/
theorem expectedKnown_add_le (bonus : ℕ → ℚ) (m n : ℕ) :
    expectedKnown bonus (m + n) ≤ expectedKnown bonus m + n * (51 / 40 : ℚ) := by
      fun_induction Nat.add m n <;> simp_all
      rename_i x b h
      have h_inst := expectedKnown_add_step_sum bonus x b h
      linarith [expectedKnown_add_step bonus x b h]

/-- Counting from generation index 0 changes nothing. -/
theorem expectedKnown_zero_add (bonus : ℕ → ℚ) (n : ℕ) :
    expectedKnown bonus n = expectedKnown bonus (0 + n) := by simpa using Nat.zero_add

/-- The linear budget at start index 0. -/
theorem expectedKnown_zero_add_le (bonus : ℕ → ℚ) (n : ℕ) :
    expectedKnown bonus (0 + n) ≤ expectedKnown bonus 0 + n * (51 / 40 : ℚ) := by exact expectedKnown_add_le bonus _ n

/-- The linear budget, counted from the start of the game. -/
theorem expectedKnown_le_initial (bonus : ℕ → ℚ) (n : ℕ) :
    expectedKnown bonus n ≤ expectedKnown bonus 0 + n * (51 / 40 : ℚ) := by
      rw [expectedKnown_zero_add]
      apply expectedKnown_zero_add_le

/-- After `n` advances, at most `5 + n * 51/40` known stars are expected, whatever the research
schedule. -/
theorem expectedKnown_le (bonus : ℕ → ℚ) (n : ℕ) :
    expectedKnown bonus n ≤ 5 + n * (51 / 40 : ℚ) := by
      (
        have h1 := expectedKnown_zero bonus
        have h2 := expectedKnown_zero_add_le bonus n
        have h3 := expectedKnown_zero_add bonus n
        linarith
      )

/-- Arithmetic of the full budget: `5 + 59 * 51/40 = 3209/40`. -/
theorem full_budget_chain (x : ℚ) (hx : x ≤ 5 + ((59 : ℕ) : ℚ) * (51 / 40 : ℚ)) :
    x ≤ 3209 / 40 := by exact by linarith

/-- A value within the full budget lies below the first deep-sky rank. -/
theorem lt_firstDeepSkyRank_of_le_full_budget (x : ℚ) (hx : x ≤ 3209 / 40) :
    x < firstDeepSkyRank := by
      (
        unfold firstDeepSkyRank
        nlinarith
      )

/-- The full budget at Generation 60. -/
theorem expectedKnown_gen60_le_full (bonus : ℕ → ℚ) : expectedKnown bonus 59 ≤ 3209 / 40 := by exact full_budget_chain _ (expectedKnown_le bonus _)

/-- **Deep-sky starvation at Generation 60.** For every research schedule, even one with the
maximal discovery chance from the first turn, the expected number of known stars after the 59
advances to Generation 60 is at most `3209/40 = 80.225`, below rank 86 of the first star beyond
60 LY. This bounds the expected value; a lucky run may still get further. -/
theorem fifo_deep_sky_starvation_gen60 (bonus : ℕ → ℚ) :
    expectedKnown bonus 59 ≤ 3209 / 40 ∧
      expectedKnown bonus 59 < firstDeepSkyRank := by exact ⟨expectedKnown_gen60_le_full bonus, lt_firstDeepSkyRank_of_le_full_budget _ (expectedKnown_gen60_le_full bonus)⟩

/-- Two advances with a chance of at most 1/2 add at most one expected star. -/
theorem expectedKnown_two_le (bonus : ℕ → ℚ)
    (h0 : discoveryChance (bonus 0) ≤ 1 / 2) (h1 : discoveryChance (bonus 1) ≤ 1 / 2) :
    expectedKnown bonus 2 ≤ 6 := by
      rw [expectedKnown_succ]
      simp only [expectedKnown_succ]
      rw [expectedKnown_zero]
      have := @expectedDiscoveriesPerGen_le_half
      have hc0 := this (discoveryChance (bonus 0)) h0
      have hc1 := this (discoveryChance (bonus 1)) h1
      linarith

/-- The last 57 of the 59 advances add at most `57 * 51/40` expected stars. -/
theorem expectedKnown_gen60_le_from_two (bonus : ℕ → ℚ) :
    expectedKnown bonus 59 ≤ expectedKnown bonus 2 + 57 * (51 / 40 : ℚ) := by exact expectedKnown_add_le bonus _ _

/-- Arithmetic of the early-tier budget. -/
theorem early_budget_chain (x y : ℚ) (hx : x ≤ y + 57 * (51 / 40 : ℚ)) (hy : y ≤ 6) :
    x ≤ 3147 / 40 := by exact by linarith

-- From here on, only the lemmas above are needed, not the 59 summands themselves.
attribute [local irreducible] expectedKnown

/-- The budget at Generation 60 if at most 6 stars are expected after two advances. -/
theorem expectedKnown_gen60_le_of_two_le (bonus : ℕ → ℚ) (h : expectedKnown bonus 2 ≤ 6) :
    expectedKnown bonus 59 ≤ 3147 / 40 := by exact early_budget_chain (expectedKnown bonus 59) (expectedKnown bonus 2) (expectedKnown_gen60_le_from_two bonus) h

/-- The early-tier budget: `6 + 57 * 51/40 = 3147/40`. -/
theorem expectedKnown_gen60_early_le (bonus : ℕ → ℚ)
    (h0 : discoveryChance (bonus 0) ≤ 1 / 2) (h1 : discoveryChance (bonus 1) ≤ 1 / 2) :
    expectedKnown bonus 59 ≤ 3147 / 40 := by exact expectedKnown_gen60_le_of_two_le bonus (expectedKnown_two_le bonus h0 h1)

/-- The early-tier budget lies below the first deep-sky rank. -/
theorem early_budget_lt_rank : (3147 / 40 : ℚ) < firstDeepSkyRank := by
  (
    unfold firstDeepSkyRank
    nlinarith
  )

/-- The sharper budget if the chance is at most 1/2 during the first two advances:
`3147/40 = 78.675` expected stars. -/
theorem fifo_deep_sky_starvation_gen60_early_tiers (bonus : ℕ → ℚ)
    (h0 : discoveryChance (bonus 0) ≤ 1 / 2) (h1 : discoveryChance (bonus 1) ≤ 1 / 2) :
    expectedKnown bonus 59 ≤ 3147 / 40 ∧ (3147 / 40 : ℚ) < firstDeepSkyRank := by exact ⟨expectedKnown_gen60_early_le bonus h0 h1, early_budget_lt_rank⟩

/-- The expected number of known stars at Generation 60 does not even exhaust the 85 stars within
60 LY. -/
theorem expectedKnown_gen60_lt_nearStars (bonus : ℕ → ℚ) :
    expectedKnown bonus 59 < nearStars := by grind [expectedKnown, nearStars, expectedDiscoveriesPerGen, discoveryChance, expectedKnown_zero, expectedKnown_zero_add_le, expectedKnown_succ_le]

/-- **Constructive fix.** If the second roll draws from the shell beyond 60 LY, then a chance of
at least 3/5 over at least 30 generations yields at least 9 expected deep-sky draws, the size of
the catalog's far band. Tier 3 reaches only 100 LY (`src/legacy_of_stars_v3.py:73-76`), so 7 of
those 9 stars are resolvable today. The engine makes the second roll only for `chance > 3/5`. -/
theorem shell_split_discovery_reaches_deep_sky (G chance : ℚ) (hG : 30 ≤ G)
    (hc : 3 / 5 ≤ chance) :
    3 / 10 ≤ chance / 2 ∧ 9 ≤ expectedShellDraws G chance := by
      refine ⟨?_, ?_⟩
      · (rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
      · simp [expectedShellDraws]
        nlinarith

/-! ## Part II: stage crossings within 40 generations -/

/-- Share of the uniform distribution on `[a, b]` that falls into `[lo, hi)`. For a degenerate
interval (`a = b`, so `b - a = 0`) the quotient is `0` by Mathlib's convention `x / 0 = 0`. This
case does not occur in `ageIntervalProb`: `a < b` holds on all three age strata of the engine. -/
def uniformOverlap (lo hi a b : ℚ) : ℚ := max 0 (min hi b - max lo a) / (b - a)

/-- `P(lo ≤ A < hi)` for the initial civilization age `A` of `_roll_civilization`
(`src/legacy_of_stars_v3.py:463-473`): weight 27/40 on `[150, 5000]`, 9/40 on `[10, 90]` and 1/10
on `[1000, 100000]`. -/
def ageIntervalProb (lo hi : ℚ) : ℚ :=
  27 / 40 * uniformOverlap lo hi 150 5000 + 9 / 40 * uniformOverlap lo hi 10 90 +
    1 / 10 * uniformOverlap lo hi 1000 100000

/-- `STAGE_AGE_THRESHOLDS` (`src/civ_timeline.py:46`). -/
def stageThresholds : Finset ℚ := {50, 200, 1000, 10000, 100000}

/-- Some stage threshold lies in `(A, A + 1000]`: a civilization of age `A` advances at least once
within 40 generations of 25 years. -/
def CrossesStage (A : ℚ) : Prop := ∃ T ∈ stageThresholds, A < T ∧ T ≤ A + 1000

/-- Number of stage thresholds in `(A, A + 1000]`. -/
def stageCrossingCount (A : ℚ) : ℕ :=
  (stageThresholds.filter fun T => A < T ∧ T ≤ A + 1000).card

/-- The overlap share is never negative. -/
theorem uniformOverlap_nonneg (lo hi a b : ℚ) (h : a < b) : 0 ≤ uniformOverlap lo hi a b := by
  (
    unfold uniformOverlap
    positivity
  )

/-- Interval probabilities are never negative. -/
theorem ageIntervalProb_nonneg (lo hi : ℚ) : 0 ≤ ageIntervalProb lo hi := by grind [ageIntervalProb, uniformOverlap_nonneg]

/-- The mixture has total mass one. -/
theorem ageIntervalProb_total_eq_one : ageIntervalProb 0 100000 = 1 := by
  try simp only
  decide +kernel

/-- The five stage thresholds as a disjunction. -/
theorem mem_stageThresholds (T : ℚ) :
    T ∈ stageThresholds ↔ T = 50 ∨ T = 200 ∨ T = 1000 ∨ T = 10000 ∨ T = 100000 := by
      constructor
      · (
          rw [← Finset.mem_singleton]
          simp_all [stageThresholds]
        )
      · simp_all [stageThresholds]

/-- The crossing condition, written out threshold by threshold. -/
theorem crossesStage_iff_thresholds (A : ℚ) :
    CrossesStage A ↔
      (A < 50 ∧ 50 ≤ A + 1000) ∨ (A < 200 ∧ 200 ≤ A + 1000) ∨ (A < 1000 ∧ 1000 ≤ A + 1000) ∨
        (A < 10000 ∧ 10000 ≤ A + 1000) ∨ (A < 100000 ∧ 100000 ≤ A + 1000) := by
          constructor
          · intro h
            have := @LegacyOfStars.CalibrationNoGo.mem_stageThresholds
            (simp only [LegacyOfStars.CalibrationNoGo.CrossesStage, LegacyOfStars.CalibrationNoGo.stageThresholds] at *; have hc0 := this A; first | linarith | nlinarith | grind | (simp_all; done))
          · intro h
            unfold LegacyOfStars.CalibrationNoGo.CrossesStage at *
            simp only [LegacyOfStars.CalibrationNoGo.mem_stageThresholds]
            · simp_all [stageThresholds]

/-- For nonnegative ages, the five threshold windows merge into three intervals. -/
theorem threshold_windows_iff (A : ℚ) (hA : 0 ≤ A) :
    ((A < 50 ∧ 50 ≤ A + 1000) ∨ (A < 200 ∧ 200 ≤ A + 1000) ∨ (A < 1000 ∧ 1000 ≤ A + 1000) ∨
        (A < 10000 ∧ 10000 ≤ A + 1000) ∨ (A < 100000 ∧ 100000 ≤ A + 1000)) ↔
      A < 1000 ∨ (9000 ≤ A ∧ A < 10000) ∨ (99000 ≤ A ∧ A < 100000) := by
        constructor
        · intro h
          grind [ageIntervalProb, uniformOverlap_nonneg]
        · intro h
          grind (splits := 4) (ematch := 3)

/-- Ages at which at least one stage threshold is crossed within 1,000 years. -/
theorem crossesStage_iff (A : ℚ) (hA : 0 ≤ A) :
    CrossesStage A ↔
      A < 1000 ∨ (9000 ≤ A ∧ A < 10000) ∨ (99000 ≤ A ∧ A < 100000) := by
        constructor
        · intro h
          exact (threshold_windows_iff A hA).mp ((crossesStage_iff_thresholds A).mp h)
        · intro h
          rw [crossesStage_iff_thresholds]
          rw [← crossesStage_iff_thresholds]
          exact (crossesStage_iff_thresholds A).mpr ((threshold_windows_iff A hA).mpr h)

/-- The three crossing intervals are pairwise disjoint. -/
theorem crossing_intervals_disjoint :
    Disjoint (Set.Ico (0 : ℚ) 1000) (Set.Ico 9000 10000) ∧
      Disjoint (Set.Ico (0 : ℚ) 1000) (Set.Ico 99000 100000) ∧
      Disjoint (Set.Ico (9000 : ℚ) 10000) (Set.Ico 99000 100000) := by
        refine ⟨?_, ?_⟩
        · norm_num
        · refine ⟨?_, ?_⟩
          · norm_num
          · norm_num

/-- The young interval carries almost all of the crossing probability. -/
theorem ageIntervalProb_young : ageIntervalProb 0 1000 = 333 / 970 := by
  try simp only
  decide +kernel

/-- The interval below the 10,000-year threshold. -/
theorem ageIntervalProb_interstellar : ageIntervalProb 9000 10000 = 1 / 990 := by
  try simp only
  decide +kernel

/-- The interval below the 100,000-year threshold. -/
theorem ageIntervalProb_postBiological : ageIntervalProb 99000 100000 = 1 / 990 := by
  try simp only
  decide +kernel

/-- **Exact stage-crossing probability.** A civilization crosses at least one stage threshold
within 40 generations with probability `33161/96030`, about 34.5 %. -/
theorem stage_cross_prob_40gen_exact :
    ageIntervalProb 0 1000 + ageIntervalProb 9000 10000 + ageIntervalProb 99000 100000 =
      33161 / 96030 := by
        rw [ageIntervalProb_young]
        try rw [ageIntervalProb_interstellar]
        try rw [ageIntervalProb_postBiological]
        ring1

/-- The crossing probability is strictly below 35 %. -/
theorem stage_cross_prob_40gen_lt :
    ageIntervalProb 0 1000 + ageIntervalProb 9000 10000 + ageIntervalProb 99000 100000 <
      7 / 20 := by
        rw [stage_cross_prob_40gen_exact]
        linarith

/-! ### The coupled T5 budget -/

/-- Living civilizations per star of full habitability weight: `BASE_CIV_CHANCE` times the share
that is not extinct at first observation. -/
def liveDensity (pCiv eObs : ℚ) : ℚ := pCiv * (1 - eObs)

/-- Living density of the pre-T1 baseline: `BASE_CIV_CHANCE = 0.26` and 25 % extinct. -/
def baseLiveDensity : ℚ := 26 / 100 * (3 / 4)

/-- Sky-change budget per 40 generations when each watched living civilization contributes at most
one stage advance (probability `33161/96030`) plus the mortality budget `dMsg`. Strategy and
attitude drift contribute nothing, because `observed_change`
(`src/legacy_of_stars_v3.py:87-94`) hides them. -/
def expectedSkyChanges40 (studyCapacity pCiv eObs dMsg : ℚ) : ℚ :=
  studyCapacity * (pCiv * (1 - eObs)) * (33161 / 96030 + dMsg)

/-- The same budget with an additional observable modulation rate `νObs` per watched living
civilization, for example a visible change of beacon or posture. -/
def expectedSkyChangesDecoupled (studyCapacity pCiv eObs dMsg νObs : ℚ) : ℚ :=
  studyCapacity * (pCiv * (1 - eObs)) * (33161 / 96030 + dMsg + νObs)

/-- The baseline living density is 0.195. -/
theorem baseLiveDensity_eq : baseLiveDensity = 39 / 200 := by
  (
    unfold baseLiveDensity
    ring
  )

/-- The ceiling of 20 % above the baseline is 0.234. -/
theorem liveDensity_ceiling_eq : 6 / 5 * baseLiveDensity = 117 / 500 := by
  (
    unfold baseLiveDensity
    ring
  )

/-- At most `13689/2500 = 5.4756` living civilizations are watched within the ceilings. -/
theorem watched_living_le (studyCapacity pCiv eObs : ℚ) (hS0 : 0 ≤ studyCapacity)
    (hS : studyCapacity ≤ 117 / 5) (hL : pCiv * (1 - eObs) ≤ 117 / 500) :
    studyCapacity * (pCiv * (1 - eObs)) ≤ 13689 / 2500 := by nlinarith [sq_nonneg (pCiv + eObs), sq_nonneg (pCiv - eObs)]

/-- With at most `13689/2500` watched living civilizations and a message divergence between 10 % and
20 %, the single-advance budget stays below 2.99. -/
theorem single_advance_budget_lt (w dMsg : ℚ) (hw : w ≤ 13689 / 2500) (h0 : 1 / 10 ≤ dMsg)
    (h1 : dMsg ≤ 1 / 5) : w * (33161 / 96030 + dMsg) < 299 / 100 := by nlinarith

/-- The sharper form of the T5 bound: the single-advance budget stays below 2.99. -/
theorem t5_sky_budget_lt_299 : ∀ studyCapacity pCiv eObs dMsg : ℚ,
    0 ≤ studyCapacity → studyCapacity ≤ 117 / 5 → 1 / 10 ≤ dMsg → dMsg ≤ 1 / 5 →
    pCiv * (1 - eObs) ≤ 117 / 500 →
    expectedSkyChanges40 studyCapacity pCiv eObs dMsg < 299 / 100 := by
      (
        intro studyCapacity pCiv eObs dMsg a a1 a2 a3 a4
        exact single_advance_budget_lt _ dMsg (watched_living_le studyCapacity pCiv eObs a a1 a4) a2 a3
      )

/-- **T5 no-go for the single-advance budget.** Within the study capacity, the message-divergence
band and the +20 % ceiling on living density, the budget stays below the lower target of 3 sky
changes (`scripts/calibrate_timelines.py:49-52`). The extinction band `1/5 ≤ eObs ≤ 3/10` and
`0 ≤ pCiv` are not needed: the bound holds for all rational `pCiv` and `eObs` below the ceiling.

The budget counts at most one stage advance per civilization. For the expected number of events
see `t5_event_count_admits_target`. -/
theorem t5_calibration_no_go_theorem : ∀ studyCapacity pCiv eObs dMsg : ℚ,
    0 ≤ studyCapacity → studyCapacity ≤ 117 / 5 → 1 / 10 ≤ dMsg → dMsg ≤ 1 / 5 →
    pCiv * (1 - eObs) ≤ 117 / 500 →
    expectedSkyChanges40 studyCapacity pCiv eObs dMsg < 3 := by
      (
        intro studyCapacity pCiv eObs dMsg a a1 a2 a3 a4
        have h1 := LegacyOfStars.CalibrationNoGo.t5_sky_budget_lt_299 studyCapacity pCiv eObs dMsg a a1 a2 a3 a4
        linarith
      )

/-- The no-go margin is thin: an admissible corner exceeds 2.98, so the conclusion depends on the
assumed study capacity of `117/5`. -/
theorem t5_no_go_margin_is_thin :
    (39 / 125 : ℚ) * (1 - 1 / 4) = 117 / 500 ∧
      298 / 100 < expectedSkyChanges40 (117 / 5) (39 / 125) (1 / 4) (1 / 5) := by
        refine ⟨?_, ?_⟩
        · norm_num
        · (simp only [expectedSkyChanges40]; linarith)

/-- Observable modulation adds exactly `νObs` changes per watched living civilization. -/
theorem expectedSkyChangesDecoupled_eq (studyCapacity pCiv eObs dMsg νObs : ℚ) :
    expectedSkyChangesDecoupled studyCapacity pCiv eObs dMsg νObs =
      expectedSkyChanges40 studyCapacity pCiv eObs dMsg +
        studyCapacity * liveDensity pCiv eObs * νObs := by
          (
            unfold expectedSkyChangesDecoupled expectedSkyChanges40 liveDensity
            ring
          )

/-- **Decoupled modulation makes the joint target feasible.** Study capacity 22, the baseline
density, 25 % extinct, 15 % divergence and `νObs = 1/2` meet every T5 constraint, and the budget
lies in the target band of 3 to 6. -/
theorem t5_decoupled_beacon_drift_resolves_no_go :
    ∃ studyCapacity pCiv eObs dMsg νObs : ℚ,
      studyCapacity = 22 ∧ pCiv = 26 / 100 ∧ eObs = 1 / 4 ∧ dMsg = 3 / 20 ∧ νObs = 1 / 2 ∧
      (1 / 5 ≤ eObs ∧ eObs ≤ 3 / 10) ∧ (1 / 10 ≤ dMsg ∧ dMsg ≤ 1 / 5) ∧
      (4 / 5 * (39 / 200) ≤ pCiv * (1 - eObs) ∧ pCiv * (1 - eObs) ≤ 6 / 5 * (39 / 200)) ∧
      pCiv * (1 - eObs) = baseLiveDensity ∧
      3 ≤ expectedSkyChangesDecoupled studyCapacity pCiv eObs dMsg νObs ∧
      expectedSkyChangesDecoupled studyCapacity pCiv eObs dMsg νObs ≤ 6 := by grind [baseLiveDensity, expectedSkyChangesDecoupled]

/-! ### Counting every stage advance

`_observe_sky` (`src/legacy_of_stars_v3.py:1322-1346`) emits one event per advance, and the metric
adds up all events. The expected number of advances is the sum over all thresholds `T` of the
probability that `A` lies in `[T - 1000, T)`. -/

/-- Expected number of stage advances of one civilization within 40 generations. -/
def expectedStageCrossings40 : ℚ :=
  ageIntervalProb 0 50 + ageIntervalProb 0 200 + ageIntervalProb 0 1000 +
    ageIntervalProb 9000 10000 + ageIntervalProb 99000 100000

/-- Sky-change budget per 40 generations with every stage advance counted. -/
def expectedSkyEvents40 (studyCapacity pCiv eObs dMsg : ℚ) : ℚ :=
  studyCapacity * (pCiv * (1 - eObs)) * (expectedStageCrossings40 + dMsg)

/-- A civilization of age 40 crosses three thresholds (50, 200 and 1000) within 1,000 years. -/
theorem stageCrossingCount_young : stageCrossingCount 40 = 3 := by
  try simp only
  decide +kernel

/-- The expected number of advances is `105983 / 153648`, about 0.69 and thus twice the probability of
at least one advance. -/
theorem expectedStageCrossings40_exact : expectedStageCrossings40 = 105983 / 153648 := by
  try simp only
  decide +kernel

/-- **The no-go does not extend to the event count.** With every advance counted, study capacity
22, the baseline density, 25 % extinct and 15 % divergence satisfy all premises of
`t5_calibration_no_go_theorem`, yet the budget lies in the target band of 3 to 6. -/
theorem t5_event_count_admits_target :
    (22 : ℚ) ≤ 117 / 5 ∧ (26 / 100 : ℚ) * (1 - 1 / 4) = baseLiveDensity ∧
      baseLiveDensity ≤ 117 / 500 ∧
      3 ≤ expectedSkyEvents40 22 (26 / 100) (1 / 4) (3 / 20) ∧
      expectedSkyEvents40 22 (26 / 100) (1 / 4) (3 / 20) ≤ 6 := by
        refine ⟨?_, ?_⟩
        · norm_num
        · refine ⟨?_, ?_⟩
          · (simp only [baseLiveDensity]; ring1)
          · refine ⟨?_, ?_⟩
            · (simp only [baseLiveDensity]; linarith)
            · refine ⟨?_, ?_⟩
              · ((try simp only); decide +kernel)
              · ((try simp only); decide +kernel)

end LegacyOfStars.CalibrationNoGo
