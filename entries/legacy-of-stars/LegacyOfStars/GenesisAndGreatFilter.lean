-- SPDX-License-Identifier: MIT
import LegacyOfStars.Basic

/-!
# Great Filter, Genesis arks and the existence dichotomy

Formal model of three mechanisms of `mikhashev/legacy-of-stars-2` at commit `ca8b95e0`:

* the Dual-DNA integration rules and the self-destruct risk
  (`src/integration_progress.py:65-139`, `src/legacy_of_stars_v3.py:2010`, `2022-2024`, `2134-2151`),
* the Genesis ark, its flight time and the four colony stages
  (`src/genesis_project.py:25-33`, `155-183`),
* the outcome of a mature colony (`src/genesis_project.py:185-230`), including an audit finding:
  the allied greeting arrives without any light delay.

## What the theorems do and do not say

All rates, speeds and ages are constants of the game, not measurements. Decimal constants are exact
rationals here, whereas the engine uses floating point.

The survival theorems compare two constant hazards over 40 generations. `integrated_floor_is_fixed`
and `crisis_cap_is_fixed` show that both hazards reproduce themselves under the engine's update.
They do not describe the generations before the floor or the cap is reached.

The existence dichotomy is conditional. It assumes a habitable star and an Earth program that does
launch an ark when no alien attack stops it. The ark never fails in the engine, and the model keeps
this. The program must still exist when the colony matures, because the engine stops at game over.
The first case of the dichotomy is a case split on the unknown sky, not a proof that independent
aliens exist. `exogenousCiv` is a fixed snapshot, so civilizations that the engine adds later are
not part of the model.
-/

namespace LegacyOfStars.GenesisAndGreatFilter

/-! ## Dual-DNA integration rules -/

/-- `IntegrationProgress.get_filter_risk_modifier` (`src/integration_progress.py:65-91`). -/
def filterRiskModifier (gen : ℕ) (level : ℚ) : ℚ :=
  if gen ≤ 30 then 1 else if level < 3 / 10 then 6 / 5 else if 7 / 10 ≤ level then 7 / 10 else 1

/-- `IntegrationProgress.get_support_penalty` (`src/integration_progress.py:93-109`). -/
def supportPenalty (gen : ℕ) (level : ℚ) : ℚ :=
  if gen ≤ 30 then 0 else if level < 3 / 10 then -10 else 0

/-- `IntegrationProgress.get_research_efficiency` (`src/integration_progress.py:111-130`). -/
def researchEfficiency (gen : ℕ) (level : ℚ) : ℚ :=
  if gen ≤ 30 then 1 else if level < 3 / 10 then 17 / 20 else 1

/-- `IntegrationProgress.can_research_tier5` (`src/integration_progress.py:132-139`). -/
def canResearchTier5 (level : ℚ) : Bool := decide (2 / 5 ≤ level)

/-- The change of the raw risk in one generation (`src/legacy_of_stars_v3.py:2142-2149`). -/
def riskDelta (gen : ℕ) (level : ℚ) : ℚ :=
  if gen ≤ 30 then 1 / 2000
  else if level < 3 / 10 then 3 / 2000
  else if level < 7 / 10 then 1 / 2000
  else -(1 / 1000)

/-- The lower clamp: `RISK_FLOOR = 0.001` after the grace period, else `0`
(`src/legacy_of_stars_v3.py:2135`, `2150`). -/
def riskFloor (gen : ℕ) : ℚ := if gen ≤ 30 then 0 else 1 / 1000

/-- `ContactProgram._next_self_destruct_risk` with `RISK_CAP = 0.08`
(`src/legacy_of_stars_v3.py:2138-2151`). -/
def nextSelfDestructRisk (gen : ℕ) (level risk : ℚ) : ℚ :=
  max (riskFloor gen) (min (2 / 25) (risk + riskDelta gen level))

/-- The chance of self-destruction that is rolled in one generation
(`src/legacy_of_stars_v3.py:2022-2024`). -/
def effectiveSelfDestructProb (gen : ℕ) (level risk : ℚ) : ℚ :=
  if gen ≤ 30 then 0 else risk * filterRiskModifier gen level

/-- During the grace period humanity cannot destroy itself. -/
theorem grace_period_zero_self_destruct (gen : ℕ) (level risk : ℚ) (hg : gen ≤ 30) :
    effectiveSelfDestructProb gen level risk = 0 := by simp_all [effectiveSelfDestructProb]

/-- During the grace period all integration effects are neutral. -/
theorem grace_period_neutral (gen : ℕ) (level : ℚ) (hg : gen ≤ 30) :
    filterRiskModifier gen level = 1 ∧ supportPenalty gen level = 0 ∧
      researchEfficiency gen level = 1 := by
        refine ⟨?_, ?_⟩
        · simp_all [filterRiskModifier]
        · refine ⟨?_, ?_⟩
          · simp_all [supportPenalty]
          · simp_all [researchEfficiency]

/-- After the grace period low integration raises the risk by 20 %, costs 10 points of support and
15 % of research, and locks tier 5. -/
theorem crisis_penalties (gen : ℕ) (level : ℚ) (hg : 30 < gen) (hl : level < 3 / 10) :
    filterRiskModifier gen level = 6 / 5 ∧ supportPenalty gen level = -10 ∧
      researchEfficiency gen level = 17 / 20 ∧ canResearchTier5 level = false := by
        refine ⟨?_, ?_⟩
        · simp_all [filterRiskModifier]
        · refine ⟨?_, ?_⟩
          · simp_all [supportPenalty]
          · refine ⟨?_, ?_⟩
            · simp_all [researchEfficiency]
            · grind [canResearchTier5]

/-- High integration lowers the risk by 30 %, has no penalties and unlocks tier 5. -/
theorem integrated_benefits (gen : ℕ) (level : ℚ) (hg : 30 < gen) (hl : 7 / 10 ≤ level) :
    filterRiskModifier gen level = 7 / 10 ∧ supportPenalty gen level = 0 ∧
      researchEfficiency gen level = 1 ∧ canResearchTier5 level = true := by
        refine ⟨?_, ?_⟩
        · grind [filterRiskModifier]
        · refine ⟨?_, ?_⟩
          · grind [supportPenalty]
          · refine ⟨?_, ?_⟩
            · grind [researchEfficiency]
            · grind [canResearchTier5]

/-- The risk modifier always lies between 0.7 and 1.2. -/
theorem filterRiskModifier_bounds (gen : ℕ) (level : ℚ) :
    7 / 10 ≤ filterRiskModifier gen level ∧ filterRiskModifier gen level ≤ 6 / 5 := by
      refine ⟨?_, ?_⟩
      · grind [filterRiskModifier]
      · grind [filterRiskModifier]

/-- More integration never raises the risk modifier. -/
theorem filterRiskModifier_antitone (gen : ℕ) (l₁ l₂ : ℚ) (h : l₁ ≤ l₂) :
    filterRiskModifier gen l₂ ≤ filterRiskModifier gen l₁ := by grind [LegacyOfStars.GenesisAndGreatFilter.filterRiskModifier]

/-- The floor after the grace period. -/
theorem riskFloor_post_grace (gen : ℕ) (hg : 30 < gen) : riskFloor gen = 1 / 1000 := by simp_all [riskFloor]

/-- A clamp never exceeds its upper end. -/
theorem clamp_le (a b c : ℚ) (h : a ≤ c) : max a (min c b) ≤ c := by rcases max_cases a (min c b) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [min_le_left c b]

/-- The floor takes only two values. -/
theorem riskFloor_values (gen : ℕ) : riskFloor gen = 0 ∨ riskFloor gen = 1 / 1000 := by exact ite_eq_or_eq (gen ≤ 30) 0 (1 / 1000)

/-- The floor is nonnegative. -/
theorem riskFloor_nonneg (gen : ℕ) : 0 ≤ riskFloor gen := by
  (
    unfold riskFloor
    positivity
  )

/-- Both values of the floor are below the cap. -/
theorem le_cap_of_values (x : ℚ) (h : x = 0 ∨ x = 1 / 1000) : x ≤ 2 / 25 := by
  have h_step : x = (0 : ℚ) ∨ x ≠ (0 : ℚ) := by (exact eq_or_ne _ _; done)
  rcases h_step with h_step | h_step <;> (simp_all; try clear h_step)
  · norm_num
  · norm_num

/-- The floor is nonnegative and below the cap. -/
theorem riskFloor_bounds (gen : ℕ) : 0 ≤ riskFloor gen ∧ riskFloor gen ≤ 2 / 25 := by exact ⟨riskFloor_nonneg gen, le_cap_of_values _ (riskFloor_values gen)⟩

/-- The update never exceeds the cap. -/
theorem next_le_riskCap (gen : ℕ) (level risk : ℚ) :
    nextSelfDestructRisk gen level risk ≤ 2 / 25 := by
      (
        unfold LegacyOfStars.GenesisAndGreatFilter.nextSelfDestructRisk
        unfold LegacyOfStars.GenesisAndGreatFilter.riskFloor LegacyOfStars.GenesisAndGreatFilter.riskDelta
        (
          have riskFloor_bounds : 0 ≤ LegacyOfStars.GenesisAndGreatFilter.riskFloor gen ∧ LegacyOfStars.GenesisAndGreatFilter.riskFloor gen ≤ 2 / 25 := by
            have h1 : 0 ≤ LegacyOfStars.GenesisAndGreatFilter.riskFloor gen := by
              exact LegacyOfStars.GenesisAndGreatFilter.riskFloor_nonneg gen
            refine ⟨h1, ?_⟩
            exact LegacyOfStars.GenesisAndGreatFilter.le_cap_of_values _ (LegacyOfStars.GenesisAndGreatFilter.riskFloor_values gen)
          exact LegacyOfStars.GenesisAndGreatFilter.clamp_le _ _ _ riskFloor_bounds.2
        )
      )

/-- The updated risk is nonnegative. -/
theorem next_nonneg (gen : ℕ) (level risk : ℚ) : 0 ≤ nextSelfDestructRisk gen level risk := by
  (
    unfold LegacyOfStars.GenesisAndGreatFilter.nextSelfDestructRisk
    unfold LegacyOfStars.GenesisAndGreatFilter.riskFloor LegacyOfStars.GenesisAndGreatFilter.riskDelta
    positivity
  )

/-- After the grace period the risk stays between `RISK_FLOOR` and `RISK_CAP`. -/
theorem post_grace_risk_bounds (gen : ℕ) (level risk : ℚ) (hg : 30 < gen) :
    1 / 1000 ≤ nextSelfDestructRisk gen level risk ∧
      nextSelfDestructRisk gen level risk ≤ 2 / 25 := by
        (
          have h1 : 1 / 1000 ≤ LegacyOfStars.GenesisAndGreatFilter.nextSelfDestructRisk gen level risk := by
            (
              have h_inst := LegacyOfStars.GenesisAndGreatFilter.riskFloor_post_grace gen hg
              grind [LegacyOfStars.GenesisAndGreatFilter.nextSelfDestructRisk, LegacyOfStars.GenesisAndGreatFilter.riskFloor]
            )
          refine ⟨h1, ?_⟩
          unfold LegacyOfStars.GenesisAndGreatFilter.nextSelfDestructRisk
          exact LegacyOfStars.GenesisAndGreatFilter.clamp_le (LegacyOfStars.GenesisAndGreatFilter.riskFloor gen) (risk + LegacyOfStars.GenesisAndGreatFilter.riskDelta gen level) (2 / 25) (LegacyOfStars.GenesisAndGreatFilter.le_cap_of_values (LegacyOfStars.GenesisAndGreatFilter.riskFloor gen) (LegacyOfStars.GenesisAndGreatFilter.riskFloor_values gen))
        )

/-- In every generation the updated risk lies between `0` and `RISK_CAP`. -/
theorem risk_bounds (gen : ℕ) (level risk : ℚ) :
    0 ≤ nextSelfDestructRisk gen level risk ∧
      nextSelfDestructRisk gen level risk ≤ 2 / 25 := by exact ⟨next_nonneg gen level risk, next_le_riskCap gen level risk⟩

/-- An integrated society loses 0.1 percentage points of risk per generation above the floor. -/
theorem integrated_risk_decreases (gen : ℕ) (level risk : ℚ) (hg : 30 < gen)
    (hl : 7 / 10 ≤ level) (hr : 1 / 500 ≤ risk) (hc : risk ≤ 2 / 25) :
    nextSelfDestructRisk gen level risk = risk - 1 / 1000 := by
      simp [nextSelfDestructRisk]
      grind [riskFloor, riskDelta]

/-- A society in crisis gains 0.15 percentage points of risk per generation below the cap. -/
theorem crisis_risk_increases (gen : ℕ) (level risk : ℚ) (hg : 30 < gen)
    (hl : level < 3 / 10) (hr : 0 ≤ risk) (hc : risk ≤ 157 / 2000) :
    nextSelfDestructRisk gen level risk = risk + 3 / 2000 := by
      simp only [nextSelfDestructRisk]
      ring
      grind [riskFloor, riskDelta]

/-- The floor is a fixed point for an integrated society. -/
theorem integrated_floor_is_fixed (gen : ℕ) (level : ℚ) (hg : 30 < gen) (hl : 7 / 10 ≤ level) :
    nextSelfDestructRisk gen level (1 / 1000) = 1 / 1000 := by
      simp only [nextSelfDestructRisk]
      ring
      grind [riskFloor, riskDelta]

/-- The cap is a fixed point for a society in crisis. -/
theorem crisis_cap_is_fixed (gen : ℕ) (level : ℚ) (hg : 30 < gen) (hl : level < 3 / 10) :
    nextSelfDestructRisk gen level (2 / 25) = 2 / 25 := by
      simp only [nextSelfDestructRisk]
      ring
      grind [riskFloor, riskDelta]

/-- The modifier is at most 1.2. -/
theorem filterRiskModifier_le (gen : ℕ) (level : ℚ) : filterRiskModifier gen level ≤ 6 / 5 := by
  exact (filterRiskModifier_bounds gen level).2

/-- A risk up to the cap times a modifier up to 1.2 is at most 9.6 %. -/
theorem mul_le_max_hazard (r m : ℚ) (hr : 0 ≤ r) (hc : r ≤ 2 / 25) (hm : m ≤ 6 / 5) :
    r * m ≤ 12 / 125 := by exact le_of_le_of_eq (le_trans (mul_le_mul_of_nonneg_left hm hr) (mul_le_mul_of_nonneg_right hc (by positivity))) (show 2 / 25 * (6 / 5) = 12 / 125 from by ring)

/-- The product of risk and modifier is at most 9.6 %. -/
theorem risk_mul_le (gen : ℕ) (level risk : ℚ) (hr : 0 ≤ risk) (hc : risk ≤ 2 / 25) :
    risk * filterRiskModifier gen level ≤ 12 / 125 := by exact mul_le_max_hazard risk (filterRiskModifier gen level) hr hc (filterRiskModifier_le gen level)

/-- A choice between zero and a number up to 9.6 % is at most 9.6 %. -/
theorem ite_zero_le (gen : ℕ) (x : ℚ) (h : x ≤ 12 / 125) :
    (if gen ≤ 30 then 0 else x) ≤ 12 / 125 := by grind

/-- The rolled chance is nonnegative. -/
theorem effective_nonneg (gen : ℕ) (level risk : ℚ) (hr : 0 ≤ risk) :
    0 ≤ effectiveSelfDestructProb gen level risk := by
      (
        unfold LegacyOfStars.GenesisAndGreatFilter.effectiveSelfDestructProb
        unfold LegacyOfStars.GenesisAndGreatFilter.filterRiskModifier
        positivity
      )

/-- The rolled chance is at most 9.6 %. -/
theorem effective_le (gen : ℕ) (level risk : ℚ) (hr : 0 ≤ risk) (hc : risk ≤ 2 / 25) :
    effectiveSelfDestructProb gen level risk ≤ 12 / 125 := by
      apply LegacyOfStars.GenesisAndGreatFilter.ite_zero_le
      apply LegacyOfStars.GenesisAndGreatFilter.risk_mul_le <;> assumption

/-- The rolled chance of self-destruction is a probability of at most 9.6 %. -/
theorem effectiveSelfDestructProb_bounds (gen : ℕ) (level risk : ℚ) (hr : 0 ≤ risk)
    (hc : risk ≤ 2 / 25) :
    0 ≤ effectiveSelfDestructProb gen level risk ∧
      effectiveSelfDestructProb gen level risk ≤ 12 / 125 := by exact ⟨effective_nonneg gen level risk hr, effective_le gen level risk hr hc⟩

/-- The hazard at the integrated floor is 0.07 % per generation. -/
theorem hybrid_floor_hazard_eq (gen : ℕ) (level : ℚ) (hg : 30 < gen) (hl : 7 / 10 ≤ level) :
    effectiveSelfDestructProb gen level (1 / 1000) = 7 / 10000 := by
      simp [effectiveSelfDestructProb]
      grind [filterRiskModifier]

/-- The hazard at the crisis cap is 9.6 % per generation. -/
theorem crisis_cap_hazard_eq (gen : ℕ) (level : ℚ) (hg : 30 < gen) (hl : level < 3 / 10) :
    effectiveSelfDestructProb gen level (2 / 25) = 12 / 125 := by
      (
        simp [effectiveSelfDestructProb]
        grind [filterRiskModifier]
      )

/-- The crisis hazard is more than 137 times the integrated hazard. -/
theorem crisis_hazard_ratio (gen : ℕ) (lo hi : ℚ) (hg : 30 < gen) (hlo : lo < 3 / 10)
    (hhi : 7 / 10 ≤ hi) :
    137 * effectiveSelfDestructProb gen hi (1 / 1000) <
      effectiveSelfDestructProb gen lo (2 / 25) := by
        simp [effectiveSelfDestructProb]
        grind [filterRiskModifier]

/-- **Great Filter dichotomy.** Over the 40 generations a colony needs to mature, a constant hazard
at the integrated floor leaves more than 97 % survival, a constant hazard at the crisis cap less
than 2 %. -/
theorem great_filter_40gen_survival_dichotomy :
    (1 - 7 / 10000 : ℚ) ^ 40 > 97 / 100 ∧ (1 - 12 / 125 : ℚ) ^ 40 < 2 / 100 := by
      refine ⟨?_, ?_⟩
      · norm_num
      · norm_num

/-- The sharper bound 97.2 % for the integrated floor. -/
theorem integrated_survival_sharp : (972 / 1000 : ℚ) < (1 - 7 / 10000 : ℚ) ^ 40 := by norm_num

/-- Survival over 40 generations at the integrated floor. -/
theorem floor_survival_product (gen : ℕ → ℕ) (hi : ℚ) (hg : ∀ k, 30 < gen k)
    (hhi : 7 / 10 ≤ hi) :
    ∏ k ∈ Finset.range 40, (1 - effectiveSelfDestructProb (gen k) hi (1 / 1000)) =
      (1 - 7 / 10000 : ℚ) ^ 40 := by
        simp only [fun (k : ℕ) => hybrid_floor_hazard_eq (gen k) hi (hg k) hhi]
        ring1

/-- Survival over 40 generations at the crisis cap. -/
theorem cap_survival_product (gen : ℕ → ℕ) (lo : ℚ) (hg : ∀ k, 30 < gen k)
    (hlo : lo < 3 / 10) :
    ∏ k ∈ Finset.range 40, (1 - effectiveSelfDestructProb (gen k) lo (2 / 25)) =
      (1 - 12 / 125 : ℚ) ^ 40 := by
        have := @crisis_cap_hazard_eq
        aesop (add safe crisis_cap_hazard_eq)

/-- More than 97 % survive 40 generations at the integrated floor. -/
theorem floor_survival_gt (gen : ℕ → ℕ) (hi : ℚ) (hg : ∀ k, 30 < gen k) (hhi : 7 / 10 ≤ hi) :
    97 / 100 < ∏ k ∈ Finset.range 40, (1 - effectiveSelfDestructProb (gen k) hi (1 / 1000)) := by
  (
    have h1 := floor_survival_product gen hi hg hhi
    linarith
  )

/-- Less than 2 % survive 40 generations at the crisis cap. -/
theorem cap_survival_lt (gen : ℕ → ℕ) (lo : ℚ) (hg : ∀ k, 30 < gen k) (hlo : lo < 3 / 10) :
    ∏ k ∈ Finset.range 40, (1 - effectiveSelfDestructProb (gen k) lo (2 / 25)) < 2 / 100 := by
  linarith [LegacyOfStars.GenesisAndGreatFilter.cap_survival_product gen lo hg hlo]

/-- The Great Filter dichotomy in terms of the engine's own hazard function. The generations may
differ, since the hazard is the same in each of them. -/
theorem great_filter_engine_dichotomy (gen : ℕ → ℕ) (lo hi : ℚ) (hg : ∀ k, 30 < gen k)
    (hlo : lo < 3 / 10) (hhi : 7 / 10 ≤ hi) :
    97 / 100 < ∏ k ∈ Finset.range 40, (1 - effectiveSelfDestructProb (gen k) hi (1 / 1000)) ∧
      ∏ k ∈ Finset.range 40, (1 - effectiveSelfDestructProb (gen k) lo (2 / 25)) < 2 / 100 := by
  exact ⟨floor_survival_gt gen hi hg hhi, cap_survival_lt gen lo hg hlo⟩

/-! ## Ark flight and colony stages -/

/-- `ark_arrival_generation` (`src/genesis_project.py:31-33`). At `FUSION_SPEED_C = 0.12`
(`src/passive_leakage.py:25`) and 25 years per generation an ark covers 3 light-years per
generation. -/
def arkArrivalGen (seedGen : ℕ) (distLy : ℚ) : ℕ := seedGen + Int.toNat ⌈distLy / 3⌉

/-- `SeededWorld.get_age_since_arrival` (`src/genesis_project.py:50-52`), negative in transit. -/
def colonyAge (currentGen arrivalGen : ℕ) : ℤ := Int.ofNat currentGen - Int.ofNat arrivalGen

/-- One call of `GenesisProject.advance_generation` for one world (`src/genesis_project.py:155-183`),
with `SELF_SUSTAINING_AGE = 10`, `INDUSTRIAL_AGE = 25` and `SPACEFLIGHT_AGE = 40` (lines 25-27).
Stage `4` is spaceflight, where the engine sets `CivilizationStage.INTERPLANETARY` (line 203). -/
def advanceColonyStage (stage : ℕ) (age : ℤ) : ℕ :=
  if stage = 0 ∧ 0 ≤ age then 1
  else if stage = 1 ∧ 10 ≤ age then 2
  else if stage = 2 ∧ 25 ≤ age then 3
  else if stage = 3 ∧ 40 ≤ age then 4
  else stage

/-- The stage of a colony `n` generations after launch, when the engine calls
`advance_generation` once in each of the generations `seedGen + 1, …, seedGen + n`. -/
def colonyStageAfter (seedGen arrivalGen : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      advanceColonyStage (colonyStageAfter seedGen arrivalGen n)
        (colonyAge (seedGen + (n + 1)) arrivalGen)

/-- The speed identity behind the divisor `3`: `0.12 * 25 = 3` light-years per generation. -/
theorem ark_lightyears_per_generation (distLy : ℚ) :
    distLy / (3 / 25) / 25 = distLy / 3 := by linarith

/-- A positive integer is at least one as a natural number. -/
theorem one_le_toNat_of_pos (z : ℤ) (h : 0 < z) : 1 ≤ z.toNat := by exact by omega

/-- Rounding up a positive number gives at least one. -/
theorem one_le_toNat_ceil_of_pos (x : ℚ) (hx : 0 < x) : 1 ≤ Int.toNat ⌈x⌉ := by exact one_le_toNat_of_pos _ (by positivity)

/-- An ark to another star is under way for at least one generation. -/
theorem ark_arrives_after_launch (seedGen : ℕ) (distLy : ℚ) (hd : 0 < distLy) :
    seedGen + 1 ≤ arkArrivalGen seedGen distLy := by exact Nat.add_le_add_left (one_le_toNat_ceil_of_pos _ (by linarith)) seedGen

/-- Rounding up to a natural number never rounds down. -/
theorem le_toNat_ceil (x : ℚ) : x ≤ ((Int.toNat ⌈x⌉ : ℕ) : ℚ) := by exact Int.ceil_le.mp (Int.self_le_toNat ⌈x⌉)

/-- The flight time in generations. -/
theorem arkArrivalGen_sub (seedGen : ℕ) (distLy : ℚ) :
    (arkArrivalGen seedGen distLy : ℚ) - seedGen = ((Int.toNat ⌈distLy / 3⌉ : ℕ) : ℚ) := by simp [arkArrivalGen]

/-- The flight time in generations times three covers the distance. -/
theorem ark_flight_covers (d : ℚ) : d ≤ 3 * ((Int.toNat ⌈d / 3⌉ : ℕ) : ℚ) := by
  have := @le_toNat_ceil
  have hc0 := this d
  grind

/-- An ark never exceeds its speed of 3 light-years per generation. -/
theorem ark_respects_fusion_speed (seedGen : ℕ) (distLy : ℚ) :
    distLy ≤ 3 * ((arkArrivalGen seedGen distLy : ℚ) - seedGen) := by simp only [arkArrivalGen_sub, ark_flight_covers]

/-- An ark to Proxima Centauri (4.24 light-years) lands two generations after launch. -/
theorem arkArrivalGen_proxima (seedGen : ℕ) :
    arkArrivalGen seedGen (424 / 100) = seedGen + 2 := by
      simp only [arkArrivalGen]
      ring
      omega

/-- One call never lowers the stage and never leaves the range up to `4`. -/
theorem advanceColonyStage_monotone_and_bounded (stage : ℕ) (age : ℤ) (hs : stage ≤ 4) :
    stage ≤ advanceColonyStage stage age ∧ advanceColonyStage stage age ≤ 4 := by
      refine ⟨?_, ?_⟩
      · grind [advanceColonyStage]
      · grind [advanceColonyStage]

/-- One call raises the stage by at most one, so no stage is ever skipped. -/
theorem advanceColonyStage_le_succ (stage : ℕ) (age : ℤ) :
    advanceColonyStage stage age ≤ stage + 1 := by grind [advanceColonyStage]

/-- Even a colony that is already old enough for spaceflight takes all four steps. -/
theorem advanceColonyStage_catches_up (age : ℤ) (ha : 40 ≤ age) :
    advanceColonyStage 0 age = 1 ∧ advanceColonyStage 1 age = 2 ∧
      advanceColonyStage 2 age = 3 ∧ advanceColonyStage 3 age = 4 := by
        refine ⟨?_, ?_⟩
        · grind [advanceColonyStage]
        · refine ⟨?_, ?_⟩
          · grind [advanceColonyStage]
          · refine ⟨?_, ?_⟩
            · grind [advanceColonyStage]
            · simp_all [advanceColonyStage]

/-- The stage that belongs to generation `g` for a landing in generation `a`. -/
def stageForm (a g : ℕ) : ℕ :=
  if g < a then 0
  else if g < a + 10 then 1
  else if g < a + 25 then 2
  else if g < a + 40 then 3
  else 4

/-- Ages compare with milestones as generations do. -/
theorem le_colonyAge_iff (g a k : ℕ) : (k : ℤ) ≤ colonyAge g a ↔ a + k ≤ g := by
  constructor
  · fun_induction Nat.add a k <;> simp_all [colonyAge]
    omega
  · fun_induction Nat.add a k <;> simp_all [colonyAge]
    omega

/-- One call at stage `0`. -/
theorem advance_zero (g a : ℕ) :
    advanceColonyStage 0 (colonyAge g a) = if a ≤ g then 1 else 0 := by simp_all [advanceColonyStage, colonyAge]

/-- One call at stage `3`. -/
theorem advance_three (g a : ℕ) :
    advanceColonyStage 3 (colonyAge g a) = if a + 40 ≤ g then 4 else 3 := by grind [advanceColonyStage, colonyAge]

/-- One call at stage `4` changes nothing. -/
theorem advance_four (age : ℤ) : advanceColonyStage 4 age = 4 := by simp [advanceColonyStage]

/-- The five phases of a colony and their stages. -/
theorem stageForm_cases (a g : ℕ) :
    (g < a ∧ stageForm a g = 0) ∨ (a ≤ g ∧ g < a + 10 ∧ stageForm a g = 1) ∨
      (a + 10 ≤ g ∧ g < a + 25 ∧ stageForm a g = 2) ∨
      (a + 25 ≤ g ∧ g < a + 40 ∧ stageForm a g = 3) ∨ (a + 40 ≤ g ∧ stageForm a g = 4) := by
  by_contra! hn
  grind [stageForm]

/-- The closed form after the transit phase. -/
theorem stageForm_succ_transit (a g : ℕ) (h : g < a) :
    stageForm a (g + 1) = if a ≤ g + 1 then 1 else 0 := by
      (
        by_contra! hn
        grind [stageForm]
      )

/-- The closed form after the industrial phase. -/
theorem stageForm_succ_industrial (a g : ℕ) (h : a + 25 ≤ g) :
    stageForm a (g + 1) = if a + 40 ≤ g + 1 then 4 else 3 := by
      (
        unfold LegacyOfStars.GenesisAndGreatFilter.stageForm
        grind
      )

/-- Two stages that equal a third one are equal. -/
theorem stage_eq_of (x y z : ℕ) (h₁ : x = z) (h₂ : y = z) : x = y := by exact by omega

/-- The step out of the transit phase. -/
theorem step_transit (a g : ℕ) (h : g < a) :
    advanceColonyStage 0 (colonyAge (g + 1) a) = stageForm a (g + 1) := by exact stage_eq_of _ _ _ (advance_zero _ a) (stageForm_succ_transit a g h)

/-- The step in the founding phase. -/
theorem step_founded (a g : ℕ) (h : a ≤ g) (h' : g < a + 10) :
    advanceColonyStage 1 (colonyAge (g + 1) a) = stageForm a (g + 1) := by grind [advanceColonyStage, colonyAge, stageForm]

/-- The step in the self-sustaining phase. -/
theorem step_sustaining (a g : ℕ) (h : a + 10 ≤ g) (h' : g < a + 25) :
    advanceColonyStage 2 (colonyAge (g + 1) a) = stageForm a (g + 1) := by grind [advanceColonyStage, colonyAge, stageForm]

/-- The step in the industrial phase. -/
theorem step_industrial (a g : ℕ) (h : a + 25 ≤ g) :
    advanceColonyStage 3 (colonyAge (g + 1) a) = stageForm a (g + 1) := by exact stage_eq_of _ _ _ (advance_three _ a) (stageForm_succ_industrial a g h)

/-- The step after spaceflight. -/
theorem step_spaceflight (a g : ℕ) (h : a + 40 ≤ g) :
    advanceColonyStage 4 (colonyAge (g + 1) a) = stageForm a (g + 1) := by
      rw [LegacyOfStars.GenesisAndGreatFilter.advance_four (LegacyOfStars.GenesisAndGreatFilter.colonyAge (g + 1) a)]
      try first | rw [LegacyOfStars.GenesisAndGreatFilter.stageForm_succ_transit a g (by first | assumption | positivity | linarith | omega | (simp; done) | (norm_num; done) | (simp_all; done))] | rw [show LegacyOfStars.GenesisAndGreatFilter.stageForm a (g + 1) = if a ≤ g + 1 then 1 else 0 from LegacyOfStars.GenesisAndGreatFilter.stageForm_succ_transit a g (by first | assumption | positivity | linarith | omega | (simp; done) | (norm_num; done) | (simp_all; done))] | simp only [LegacyOfStars.GenesisAndGreatFilter.stageForm_succ_transit a g (by first | assumption | positivity | linarith | omega | (simp; done) | (norm_num; done) | (simp_all; done))]
      skip
      (
        by_contra! hn
        grind [stageForm]
      )

/-- Combining the five phases into one step. -/
theorem advance_of_phases (A₀ A₁ B₁ A₂ B₂ A₃ B₃ A₄ : Prop) (x : ℤ) (k v : ℕ)
    (hc : (A₀ ∧ k = 0) ∨ (A₁ ∧ B₁ ∧ k = 1) ∨ (A₂ ∧ B₂ ∧ k = 2) ∨ (A₃ ∧ B₃ ∧ k = 3) ∨
      (A₄ ∧ k = 4))
    (h₀ : A₀ → advanceColonyStage 0 x = v) (h₁ : A₁ → B₁ → advanceColonyStage 1 x = v)
    (h₂ : A₂ → B₂ → advanceColonyStage 2 x = v) (h₃ : A₃ → advanceColonyStage 3 x = v)
    (h₄ : A₄ → advanceColonyStage 4 x = v) : advanceColonyStage k x = v := by · grind

/-- One call carries the closed form from one generation to the next. -/
theorem advance_stageForm (a g : ℕ) :
    advanceColonyStage (stageForm a g) (colonyAge (g + 1) a) = stageForm a (g + 1) := by
      (
        unfold LegacyOfStars.GenesisAndGreatFilter.advanceColonyStage LegacyOfStars.GenesisAndGreatFilter.stageForm LegacyOfStars.GenesisAndGreatFilter.colonyAge
        (
          have step_transit : g < a → LegacyOfStars.GenesisAndGreatFilter.advanceColonyStage 0 (LegacyOfStars.GenesisAndGreatFilter.colonyAge (g + 1) a) = LegacyOfStars.GenesisAndGreatFilter.stageForm a (g + 1) := by
            intro h
            exact LegacyOfStars.GenesisAndGreatFilter.stage_eq_of _ _ _ (LegacyOfStars.GenesisAndGreatFilter.advance_zero _ a) (LegacyOfStars.GenesisAndGreatFilter.stageForm_succ_transit a g h)
          exact LegacyOfStars.GenesisAndGreatFilter.advance_of_phases _ _ _ _ _ _ _ _ _ _ _ (LegacyOfStars.GenesisAndGreatFilter.stageForm_cases a g) step_transit (LegacyOfStars.GenesisAndGreatFilter.step_founded a g) (LegacyOfStars.GenesisAndGreatFilter.step_sustaining a g) (LegacyOfStars.GenesisAndGreatFilter.step_industrial a g) (LegacyOfStars.GenesisAndGreatFilter.step_spaceflight a g)
        )
      )

/-- At launch the ark is in transit. -/
theorem stageForm_launch (s a : ℕ) (h : s < a) : stageForm a (s + 0) = 0 := by simp_all [stageForm]

/-- One call after a stage that agrees with the closed form. -/
theorem advance_of_eq_stageForm (a g k : ℕ) (h : k = stageForm a g) :
    advanceColonyStage k (colonyAge (g + 1) a) = stageForm a (g + 1) := by
      subst h
      apply advance_stageForm

/-- The induction step of the closed form. -/
theorem stageForm_induction_step (s a n : ℕ)
    (ih : colonyStageAfter s a n = stageForm a (s + n)) :
    colonyStageAfter s a (n + 1) = stageForm a (s + (n + 1)) := by exact advance_of_eq_stageForm a _ _ ih

/-- The claim that simulation and closed form agree after `n` generations. -/
def Agrees (s a n : ℕ) : Prop := colonyStageAfter s a n = stageForm a (s + n)

/-- They agree at launch. -/
theorem agrees_zero (s a : ℕ) (h : s < a) : Agrees s a 0 := by
  (
    unfold LegacyOfStars.GenesisAndGreatFilter.Agrees
    rw [LegacyOfStars.GenesisAndGreatFilter.stageForm_launch s a h]
    try simp only [Nat.cast_zero, Nat.cast_one, zero_div, div_one, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero]
    (
      unfold LegacyOfStars.GenesisAndGreatFilter.colonyStageAfter
      omega
    )
  )

/-- They agree after one more generation. -/
theorem agrees_succ (s a n : ℕ) (h : Agrees s a n) : Agrees s a (n + 1) := by apply stageForm_induction_step <;> assumption

/-- Induction over the generations. -/
theorem agrees_induction (s a : ℕ) (h0 : Agrees s a 0)
    (hs : ∀ n, Agrees s a n → Agrees s a (n + 1)) : ∀ n, Agrees s a n := by exact Nat.rec ‹_› ‹_›

/-- They always agree. -/
theorem agrees_all (s a n : ℕ) (h : s < a) : Agrees s a n := by exact agrees_induction s a (agrees_zero s a h) (agrees_succ s a) n

/-- The simulation agrees with the closed form. -/
theorem colonyStageAfter_eq_stageForm (s a n : ℕ) (h : s < a) :
    colonyStageAfter s a n = stageForm a (s + n) := by apply agrees_all <;> assumption

/-- The stage in closed form: the engine's step-by-step update meets every milestone on time. -/
theorem colonyStageAfter_closed_form (seedGen arrivalGen n : ℕ) (h : seedGen < arrivalGen) :
    colonyStageAfter seedGen arrivalGen n =
      if seedGen + n < arrivalGen then 0
      else if seedGen + n < arrivalGen + 10 then 1
      else if seedGen + n < arrivalGen + 25 then 2
      else if seedGen + n < arrivalGen + 40 then 3
      else 4 := by exact colonyStageAfter_eq_stageForm seedGen arrivalGen n h

/-- The closed form reaches stage `4` exactly 40 generations after the landing. -/
theorem stageForm_eq_four_iff (a g : ℕ) : stageForm a g = 4 ↔ a + 40 ≤ g := by
  constructor
  · (
      by_contra! hn
      grind [stageForm]
    )
  · (
      by_contra! hn
      grind [stageForm]
    )

/-- The spaceflight criterion transferred from the closed form. -/
theorem spacefaring_aux (s a n : ℕ) (h₁ : colonyStageAfter s a n = stageForm a (s + n))
    (h₂ : stageForm a (s + n) = 4 ↔ a + 40 ≤ s + n) :
    colonyStageAfter s a n = 4 ↔ a + 40 ≤ s + n := by simp [colonyStageAfter, h₁, h₂]

/-- A colony is spacefaring exactly from 40 generations after the landing. -/
theorem colony_spacefaring_iff (seedGen arrivalGen n : ℕ) (h : seedGen < arrivalGen) :
    colonyStageAfter seedGen arrivalGen n = 4 ↔ arrivalGen + 40 ≤ seedGen + n := by exact spacefaring_aux seedGen arrivalGen n (colonyStageAfter_eq_stageForm seedGen arrivalGen n h) (stageForm_eq_four_iff arrivalGen _)

/-- The arithmetic of a landing after two generations. -/
theorem proxima_arith (a s n : ℕ) (h : a = s + 2) : a + 40 ≤ s + n ↔ 42 ≤ n := by
  constructor
  · omega
  · omega

/-- An ark lands strictly after its launch. -/
theorem launch_lt_arrival (s : ℕ) (d : ℚ) (hd : 0 < d) : s < arkArrivalGen s d := by
  (
    have h1 := ark_arrives_after_launch s d hd
    omega
  )

/-- An ark to Proxima Centauri lands after its launch. -/
theorem proxima_lt (s : ℕ) : s < arkArrivalGen s (424 / 100) := by exact launch_lt_arrival s _ (by linarith)

/-- The spaceflight criterion at Proxima Centauri in terms of the landing. -/
theorem proxima_criterion (s n : ℕ) :
    colonyStageAfter s (arkArrivalGen s (424 / 100)) n = 4 ↔
      arkArrivalGen s (424 / 100) + 40 ≤ s + n := by exact colony_spacefaring_iff s _ n (proxima_lt s)

/-- The landing date turned into a number of generations. -/
theorem proxima_landing_arith (s n : ℕ) :
    arkArrivalGen s (424 / 100) + 40 ≤ s + n ↔ 42 ≤ n := by simp only [proxima_arith, arkArrivalGen_proxima]

/-- The spaceflight date at Proxima Centauri. -/
theorem proxima_spacefaring_iff (seedGen n : ℕ) :
    colonyStageAfter seedGen (arkArrivalGen seedGen (424 / 100)) n = 4 ↔ 42 ≤ n := by simp only [proxima_criterion, proxima_landing_arith]

/-- A colony at Proxima Centauri becomes spacefaring exactly 42 generations after launch. At
25 years per generation these are `42 * 25 = 1050` years. -/
theorem proxima_spaceflight_at_42 (seedGen n : ℕ) :
    colonyStageAfter seedGen (arkArrivalGen seedGen (424 / 100)) n = 4 ↔ 42 ≤ n := by apply proxima_spacefaring_iff

/-! ## Audit finding: the greeting that outruns light -/

/-- When the engine delivers the greeting of an allied colony: in the generation of the decision
itself (`src/genesis_project.py:221-222`). -/
def alliedGreetingGen (resolveGen : ℕ) : ℕ := resolveGen

/-- When the fleet of a hostile colony arrives, at `FLEET_SPEED_C = 0.10`, that is 2.5 light-years
per generation (`src/genesis_project.py:212-216`). -/
def hostileFleetGen (resolveGen : ℕ) (distLy : ℚ) : ℕ :=
  resolveGen + max 1 (Int.toNat ⌊distLy / (5 / 2)⌋)

/-- The proposed repair: the greeting travels at the speed of light, rounded up to generations. -/
def alliedReplyGen (resolveGen : ℕ) (distLy : ℚ) : ℕ :=
  resolveGen + max 1 (Int.toNat ⌈distLy / 25⌉)

/-- A signal sent in generation `sent` over `distLy` light-years is causal if light, which covers 25
light-years per generation, has arrived by generation `received`. -/
def LightConeConsistent (sent received : ℕ) (distLy : ℚ) : Prop :=
  distLy ≤ 25 * ((received : ℚ) - sent)

/-- **Audit finding.** An allied colony at any positive distance is heard in the generation of its
decision. The delay `0` is below the light travel time, while a hostile fleet from the same star
takes at least one generation. The engine states "no FTL in this universe"
(`src/legacy_of_stars_v3.py:1449`). -/
theorem genesis_allied_greeting_instantaneous_ftl (seedGen : ℕ) (distLy : ℚ) (hd : 0 < distLy) :
    let resolveGen := arkArrivalGen seedGen distLy + 40
    ((alliedGreetingGen resolveGen : ℚ) - resolveGen = 0 ∧ 0 < distLy / 25) ∧
      ¬ LightConeConsistent resolveGen (alliedGreetingGen resolveGen) distLy ∧
      resolveGen + 1 ≤ hostileFleetGen resolveGen distLy := by
        intro resolveGen
        refine ⟨?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · (simp +zetaDelta only [LegacyOfStars.GenesisAndGreatFilter.alliedGreetingGen] at *; first | rfl | assumption | grind)
          · linarith
        · refine ⟨?_, ?_⟩
          · intro h
            (simp +zetaDelta only [LegacyOfStars.GenesisAndGreatFilter.LightConeConsistent, LegacyOfStars.GenesisAndGreatFilter.alliedGreetingGen] at *; first | rfl | assumption | grind)
          · (simp +zetaDelta only [LegacyOfStars.GenesisAndGreatFilter.hostileFleetGen] at *; first | rfl | assumption | grind)

/-- Rounding down to a natural number loses less than one. -/
theorem lt_toNat_floor_add_one (x : ℚ) : x < ((Int.toNat ⌊x⌋ : ℕ) : ℚ) + 1 := by exact Nat.lt_floor_add_one x

/-- A flight of `max 1 ⌊d / 2.5⌋` generations leaves light enough time for `d` light-years. -/
theorem fleet_delay_bound (d : ℚ) (m : ℕ) (h : d / (5 / 2) < (m : ℚ) + 1) :
    d ≤ 25 * ((max 1 m : ℕ) : ℚ) := by
      (
        simp
        grind [filterRiskModifier]
      )

/-- The delay of the fleet. -/
theorem hostileFleetGen_sub (r : ℕ) (d : ℚ) :
    (hostileFleetGen r d : ℚ) - r = ((max 1 (Int.toNat ⌊d / (5 / 2)⌋) : ℕ) : ℚ) := by simp_all [hostileFleetGen]

/-- The delay of the repaired greeting. -/
theorem alliedReplyGen_sub (r : ℕ) (d : ℚ) :
    (alliedReplyGen r d : ℚ) - r = ((max 1 (Int.toNat ⌈d / 25⌉) : ℕ) : ℚ) := by simp_all [alliedReplyGen]

/-- A delay of `max 1 m` generations covers `d` light-years if `m` does. -/
theorem reply_delay_bound (d : ℚ) (m : ℕ) (h : d / 25 ≤ (m : ℚ)) :
    d ≤ 25 * ((max 1 m : ℕ) : ℚ) := by
      (
        simp
        grind [filterRiskModifier]
      )

/-- A fleet needs at least one generation. -/
theorem hostileFleetGen_after (r : ℕ) (d : ℚ) : r + 1 ≤ hostileFleetGen r d := by
  (
    unfold hostileFleetGen
    omega
  )

/-- The repaired greeting needs at least one generation. -/
theorem alliedReplyGen_after (r : ℕ) (d : ℚ) : r + 1 ≤ alliedReplyGen r d := by
  (
    unfold alliedReplyGen
    omega
  )

/-- The delay of the fleet covers the distance at the speed of light. -/
theorem fleet_delay_covers (d : ℚ) :
    d ≤ 25 * ((max 1 (Int.toNat ⌊d / (5 / 2)⌋) : ℕ) : ℚ) := by exact fleet_delay_bound d _ (lt_toNat_floor_add_one _)

/-- The delay of the repaired greeting covers the distance at the speed of light. -/
theorem reply_delay_covers (d : ℚ) :
    d ≤ 25 * ((max 1 (Int.toNat ⌈d / 25⌉) : ℕ) : ℚ) := by simp only [reply_delay_bound, le_toNat_ceil]

/-- Replacing a delay by an equal one. -/
theorem le_light_of_eq (d u x : ℚ) (hu : u = x) (h : d ≤ 25 * x) : d ≤ 25 * u := by exact by linarith

/-- The fleet leaves light enough time. -/
theorem hostile_fleet_covers (r : ℕ) (d : ℚ) :
    d ≤ 25 * ((hostileFleetGen r d : ℚ) - r) := by
      (
        unfold LegacyOfStars.GenesisAndGreatFilter.hostileFleetGen
        exact LegacyOfStars.GenesisAndGreatFilter.le_light_of_eq d _ _ (LegacyOfStars.GenesisAndGreatFilter.hostileFleetGen_sub r d) (LegacyOfStars.GenesisAndGreatFilter.fleet_delay_covers d)
      )

/-- The repaired greeting leaves light enough time. -/
theorem allied_reply_covers (r : ℕ) (d : ℚ) :
    d ≤ 25 * ((alliedReplyGen r d : ℚ) - r) := by
      (
        unfold LegacyOfStars.GenesisAndGreatFilter.alliedReplyGen
        exact LegacyOfStars.GenesisAndGreatFilter.le_light_of_eq d _ _ (LegacyOfStars.GenesisAndGreatFilter.alliedReplyGen_sub r d) (LegacyOfStars.GenesisAndGreatFilter.reply_delay_covers d)
      )

/-- The hostile branch of the same function respects the light cone. -/
theorem hostile_fleet_light_cone_consistent (resolveGen : ℕ) (distLy : ℚ) :
    LightConeConsistent resolveGen (hostileFleetGen resolveGen distLy) distLy := by
      (
        unfold LightConeConsistent
        exact hostile_fleet_covers resolveGen distLy
      )

/-- The repaired greeting respects the light cone and takes at least one generation. -/
theorem allied_reply_fix_light_cone_consistent (resolveGen : ℕ) (distLy : ℚ) :
    LightConeConsistent resolveGen (alliedReplyGen resolveGen distLy) distLy ∧
      resolveGen + 1 ≤ alliedReplyGen resolveGen distLy := by
        refine ⟨?_, ?_⟩
        · apply allied_reply_covers
        · apply alliedReplyGen_after

/-- Rounding up gives the least natural number above `x`. -/
theorem toNat_ceil_le_of_le (x : ℚ) (k : ℕ) (h : x ≤ (k : ℚ)) : Int.toNat ⌈x⌉ ≤ k := by
  simp [filterRiskModifier, Int.cast_natCast, Rat.cast_natCast, Nat.cast_nonneg, Int.toNat_le_toNat, Nat.cast_zero, Int.ceil_toNat, Rat.le_antisymm, Nat.cast_one]
  first | assumption | rfl | contradiction

/-- A causal reception leaves at least `d / 25` generations. -/
theorem delay_of_light_cone (r g : ℕ) (d : ℚ) (hg : r ≤ g) (hc : LightConeConsistent r g d) :
    d / 25 ≤ ((g - r : ℕ) : ℚ) := by
      fun_induction Nat.sub g r <;> simp_all [LegacyOfStars.GenesisAndGreatFilter.LightConeConsistent]
      · rename_i x
        linarith
      · rename_i x b h
        linarith

/-- A positive number bounds the maximum with one. -/
theorem max_one_le (x k : ℕ) (h : 1 ≤ k) (hx : x ≤ k) : max 1 x ≤ k := by exact by omega

/-- A later generation is at least one generation later. -/
theorem one_le_delay (r g : ℕ) (h : r + 1 ≤ g) : 1 ≤ g - r := by exact by omega

/-- The delay of the repaired greeting is the least causal one. -/
theorem reply_delay_le (r g : ℕ) (d : ℚ) (hg : r + 1 ≤ g) (h : d / 25 ≤ ((g - r : ℕ) : ℚ)) :
    max 1 (Int.toNat ⌈d / 25⌉) ≤ g - r := by exact max_one_le _ _ (one_le_delay r g hg) (toNat_ceil_le_of_le _ _ h)

/-- A bound on the delay bounds the arrival. -/
theorem alliedReplyGen_le_of_delay (r g : ℕ) (d : ℚ) (hg : r + 1 ≤ g)
    (h : max 1 (Int.toNat ⌈d / 25⌉) ≤ g - r) : alliedReplyGen r d ≤ g := by exact (le_colonyAge_iff g r _).1 ((le_colonyAge_iff g r _).2 (by omega))

/-- A causal reception after the decision leaves the delay of the repaired greeting. -/
theorem reply_delay_le_of_causal (r g : ℕ) (d : ℚ) (hg : r + 1 ≤ g)
    (hc : LightConeConsistent r g d) : d / 25 ≤ ((g - r : ℕ) : ℚ) := by exact delay_of_light_cone r g d (by omega) hc

/-- The delay of the repaired greeting is at most that of any causal reception. -/
theorem reply_delay_min (r g : ℕ) (d : ℚ) (hg : r + 1 ≤ g) (hc : LightConeConsistent r g d) :
    max 1 (Int.toNat ⌈d / 25⌉) ≤ g - r := by
      (
        have reply_delay_le : r + 1 ≤ g → d / 25 ≤ ↑(g - r) → Max.max 1 ⌈d / 25⌉.toNat ≤ g - r := by
          intro h h1
          exact LegacyOfStars.GenesisAndGreatFilter.max_one_le _ _ (LegacyOfStars.GenesisAndGreatFilter.one_le_delay r g hg) (LegacyOfStars.GenesisAndGreatFilter.toNat_ceil_le_of_le _ _ h1)
        exact reply_delay_le hg (LegacyOfStars.GenesisAndGreatFilter.reply_delay_le_of_causal r g d hg hc)
      )

/-- The repair is minimal: no earlier generation after the decision is causal. -/
theorem allied_reply_fix_minimal (resolveGen g : ℕ) (distLy : ℚ) (hg : resolveGen + 1 ≤ g)
    (hc : LightConeConsistent resolveGen g distLy) : alliedReplyGen resolveGen distLy ≤ g := by
  exact alliedReplyGen_le_of_delay resolveGen g distLy hg (reply_delay_min resolveGen g distLy hg hc)

/-- After the repair a greeting never arrives later than a hostile fleet would. -/
theorem allied_reply_le_hostile_fleet (resolveGen : ℕ) (distLy : ℚ) :
    alliedReplyGen resolveGen distLy ≤ hostileFleetGen resolveGen distLy := by exact allied_reply_fix_minimal resolveGen _ distLy (hostileFleetGen_after resolveGen distLy) (hostile_fleet_light_cone_consistent resolveGen distLy)

/-! ## The existence dichotomy -/

/-- The number of stars with an independent civilization that is also hostile. -/
def exogenousHostileAttacks {N : ℕ} (exogenousCiv hostileMask : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i => (exogenousCiv i && hostileMask i) = true).card

/-- Extraterrestrial intelligence at star `i` in generation `gen`: either an independent
civilization, or a sterile habitable world that a Genesis ark has seeded and that has reached
spaceflight. The second case is stage `4` of the engine, see `seeded_eti_iff_stage_four`. In the
first case the model records existence only, not a level of technology. -/
def HasSpacefaringETIAt {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (arkSeeded : Option (Fin N × ℕ)) (gen : ℕ) (i : Fin N) : Prop :=
  exogenousCiv i = true ∨
    ∃ seedGen, arkSeeded = some (i, seedGen) ∧ habitable i = true ∧ exogenousCiv i = false ∧
      arkArrivalGen seedGen (distLy i) + 40 ≤ gen

/-- Without independent civilizations there are no alien attacks. -/
theorem empty_galaxy_zero_exogenous_attacks {N : ℕ} (exogenousCiv hostileMask : Fin N → Bool)
    (h : ∀ i, exogenousCiv i = false) : exogenousHostileAttacks exogenousCiv hostileMask = 0 := by
  simp [exogenousHostileAttacks, h]

/-- Without independent civilizations every habitable star passes the sterility test of
`seed_world` (`src/genesis_project.py:111-119`): the stars that pass it are exactly the habitable
ones. -/
theorem empty_galaxy_all_habitable_seedable {N : ℕ} (exogenousCiv habitable : Fin N → Bool)
    (h : ∀ i, exogenousCiv i = false) :
    (Finset.univ.filter fun i => habitable i = true ∧ exogenousCiv i = false) =
      Finset.univ.filter fun i => habitable i = true := by aesop (add safe Finset.filter_congr)

/-- At a sterile habitable star with an ark, intelligence exists exactly from 40 generations after
the landing. -/
theorem seeded_eti_iff {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (i : Fin N) (seedGen g : ℕ) (hh : habitable i = true)
    (he : exogenousCiv i = false) :
    HasSpacefaringETIAt habitable distLy exogenousCiv (some (i, seedGen)) g i ↔
      arkArrivalGen seedGen (distLy i) + 40 ≤ g := by simp [HasSpacefaringETIAt, arkArrivalGen, hh, he]

/-- The spaceflight criterion of a seeded star. -/
theorem seeded_criterion (s n : ℕ) (d : ℚ) (hd : 0 < d) :
    colonyStageAfter s (arkArrivalGen s d) n = 4 ↔ arkArrivalGen s d + 40 ≤ s + n := by exact colony_spacefaring_iff s _ n (launch_lt_arrival s d hd)

/-- At a sterile habitable star with an ark, the definition agrees with stage `4` of the colony
simulation. -/
theorem seeded_eti_iff_stage_four {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (i : Fin N) (seedGen n : ℕ) (hd : 0 < distLy i)
    (hh : habitable i = true) (he : exogenousCiv i = false) :
    HasSpacefaringETIAt habitable distLy exogenousCiv (some (i, seedGen)) (seedGen + n) i ↔
      colonyStageAfter seedGen (arkArrivalGen seedGen (distLy i)) n = 4 := by
        constructor
        · intro h
          exact (seeded_criterion seedGen n (distLy i) hd).mpr ((seeded_eti_iff habitable distLy exogenousCiv i seedGen (seedGen + n) hh he).mp h)
        · intro h
          exact (seeded_eti_iff habitable distLy exogenousCiv i seedGen (seedGen + n) hh he).mpr ((seeded_criterion seedGen n (distLy i) hd).mp h)

/-- Without independent civilizations and without an ark there is no extraterrestrial intelligence
at all, so the launch hypothesis of the dichotomy cannot be dropped. -/
theorem no_ark_no_eti {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (h : ∀ i, exogenousCiv i = false) (gen : ℕ) (i : Fin N) :
    ¬ HasSpacefaringETIAt habitable distLy exogenousCiv none gen i := by simp [HasSpacefaringETIAt, h]

/-- An independent civilization counts in every generation, whatever Earth does. -/
theorem exogenous_eti {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (g : ℕ) (i : Fin N)
    (h : exogenousCiv i = true) : HasSpacefaringETIAt habitable distLy exogenousCiv ark g i := by
  simp [HasSpacefaringETIAt, h]

/-- The case of an empty sky: the ark brings intelligence to `i₀`. It suffices that `i₀` itself has
no independent civilization. -/
theorem eti_existence_empty_sky {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (i₀ : Fin N) (seedGen : ℕ) (hh : habitable i₀ = true)
    (h : exogenousCiv i₀ = false) :
    HasSpacefaringETIAt habitable distLy exogenousCiv (some (i₀, seedGen))
      (arkArrivalGen seedGen (distLy i₀) + 40) i₀ := by exact (seeded_eti_iff habitable distLy exogenousCiv i₀ seedGen _ hh h).2 (by omega)

/-- The existence claim in the case of an independent civilization. -/
theorem eti_core_alien {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (B : ℕ)
    (h : ∃ i, exogenousCiv i = true) :
    ∃ i g, g ≤ B ∧ HasSpacefaringETIAt habitable distLy exogenousCiv ark g i := by
      obtain ⟨i, hw⟩ := h
      aesop (add safe LegacyOfStars.GenesisAndGreatFilter.exogenous_eti)

/-- The existence claim in the case of an empty sky. It suffices that `i₀` itself has no independent
civilization. -/
theorem eti_core_empty {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (i₀ : Fin N) (seedGen : ℕ)
    (hh : habitable i₀ = true) (h : exogenousCiv i₀ = false)
    (ha : ark = some (i₀, seedGen)) :
    ∃ i g, g ≤ arkArrivalGen seedGen (distLy i₀) + 40 ∧
      HasSpacefaringETIAt habitable distLy exogenousCiv ark g i := by
        subst ha
        aesop (add safe LegacyOfStars.GenesisAndGreatFilter.eti_existence_empty_sky)

/-- The empty-sky case with the launch as a consequence of the empty sky. -/
theorem eti_core_empty_imp {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (i₀ : Fin N) (seedGen : ℕ)
    (hh : habitable i₀ = true)
    (ha : (∀ i, exogenousCiv i = false) → ark = some (i₀, seedGen))
    (h : ∀ i, exogenousCiv i = false) :
    ∃ i g, g ≤ arkArrivalGen seedGen (distLy i₀) + 40 ∧
      HasSpacefaringETIAt habitable distLy exogenousCiv ark g i := by aesop (add safe LegacyOfStars.GenesisAndGreatFilter.eti_existence_empty_sky)

/-- Some star hosts extraterrestrial intelligence in some generation up to `B`. -/
def ETIBy {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (B : ℕ) : Prop :=
  ∃ i g, g ≤ B ∧ HasSpacefaringETIAt habitable distLy exogenousCiv ark g i

/-- `ETIBy` in the case of an independent civilization. -/
theorem etiBy_alien {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (B : ℕ)
    (h : ∃ i, exogenousCiv i = true) : ETIBy habitable distLy exogenousCiv ark B := by apply eti_core_alien <;> assumption

/-- `ETIBy` in the case of an empty sky. -/
theorem etiBy_empty {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (i₀ : Fin N) (seedGen : ℕ)
    (hh : habitable i₀ = true)
    (ha : (∀ i, exogenousCiv i = false) → ark = some (i₀, seedGen))
    (h : ∀ i, exogenousCiv i = false) :
    ETIBy habitable distLy exogenousCiv ark (arkArrivalGen seedGen (distLy i₀) + 40) := by
      (
        unfold ETIBy
        exact eti_core_empty_imp habitable distLy exogenousCiv ark i₀ seedGen hh ha h
      )

/-- `ETIBy` holds if it follows in both cases. -/
theorem etiBy_of_cases {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (B : ℕ)
    (h₁ : (∃ i, exogenousCiv i = true) → ETIBy habitable distLy exogenousCiv ark B)
    (h₂ : (∀ i, exogenousCiv i = false) → ETIBy habitable distLy exogenousCiv ark B) :
    ETIBy habitable distLy exogenousCiv ark B := by
      try have this_at0 := this 0 (by norm_num)
      try have this_at1 := this 1 (by norm_num)
      try have this_at2 := this 2 (by norm_num)
      try have this_at3 := this 3 (by norm_num)
      (try norm_num at *) <;> grind

/-- `ETIBy` for every sky. -/
theorem etiBy_core {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (i₀ : Fin N) (seedGen : ℕ)
    (hh : habitable i₀ = true)
    (ha : (∀ i, exogenousCiv i = false) → ark = some (i₀, seedGen)) :
    ETIBy habitable distLy exogenousCiv ark (arkArrivalGen seedGen (distLy i₀) + 40) := by exact etiBy_of_cases habitable distLy exogenousCiv ark _ (etiBy_alien habitable distLy exogenousCiv ark _) (etiBy_empty habitable distLy exogenousCiv ark i₀ seedGen hh ha)

/-- The common core of both existence theorems: it suffices that the ark is launched if the sky is
empty. -/
theorem eti_existence_core {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (i₀ : Fin N) (seedGen : ℕ)
    (hh : habitable i₀ = true)
    (ha : (∀ i, exogenousCiv i = false) → ark = some (i₀, seedGen)) :
    ∃ i g, g ≤ arkArrivalGen seedGen (distLy i₀) + 40 ∧
      HasSpacefaringETIAt habitable distLy exogenousCiv ark g i := by apply etiBy_core <;> assumption

/-- **Existence dichotomy for any launch program.** `program` maps the number of alien attacks to
the ark that Earth sends. If it launches to a habitable star `i₀` whenever there are no attacks,
then some star hosts extraterrestrial intelligence at most `⌈d/3⌉ + 40` generations after
`seedGen`. The bound `10 ≤ seedGen` of the specification is not needed. -/
theorem eti_existence_of_launch_program {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv hostileMask : Fin N → Bool) (program : ℕ → Option (Fin N × ℕ)) (i₀ : Fin N)
    (seedGen : ℕ) (hh : habitable i₀ = true) (hp : program 0 = some (i₀, seedGen)) :
    ∃ i g, g ≤ seedGen + Int.toNat ⌈distLy i₀ / 3⌉ + 40 ∧
      HasSpacefaringETIAt habitable distLy exogenousCiv
        (program (exogenousHostileAttacks exogenousCiv hostileMask)) g i := by
          apply eti_existence_core
          · exact hh
          · intro h
            rw [empty_galaxy_zero_exogenous_attacks]
            · exact hp
            · aesop (add safe eti_existence_core)

/-- In an empty sky the program of the keystone theorem launches its ark. -/
theorem empty_sky_launch {N : ℕ} (exogenousCiv : Fin N → Bool) (i₀ : Fin N) (seedGen : ℕ)
    (h : ∀ i, exogenousCiv i = false) :
    (if ∀ j, ¬ exogenousCiv j then some (i₀, seedGen) else none) = some (i₀, seedGen) := by grind

/-- **Keystone: the existence dichotomy.** For every sky with a habitable star `i₀` and an ark that
is launched to `i₀` in generation `seedGen` if no independent civilization exists, some star hosts
extraterrestrial intelligence by generation `seedGen + ⌈d/3⌉ + 40`. -/
theorem final_boss_eti_existence_dichotomy {N : ℕ} (habitable : Fin N → Bool)
    (distLy : Fin N → ℚ) (exogenousCiv : Fin N → Bool) (i₀ : Fin N) (seedGen : ℕ)
    (_hd : ∀ i, 0 < distLy i) (hh : habitable i₀ = true) (_hs : 10 ≤ seedGen) :
    ∃ i g, g ≤ seedGen + Int.toNat ⌈distLy i₀ / 3⌉ + 40 ∧
      HasSpacefaringETIAt habitable distLy exogenousCiv
        (if ∀ j, ¬ exogenousCiv j then some (i₀, seedGen) else none) g i := by exact eti_existence_core habitable distLy exogenousCiv _ i₀ seedGen hh (empty_sky_launch exogenousCiv i₀ seedGen)

/-- The bound of the keystone theorem for a star at the distance of Proxima Centauri, that is for
`d = 424 / 100` (`106 / 25` light-years). -/
theorem proxima_bound (d : ℚ) (seedGen : ℕ) (hp : d = 424 / 100) :
    seedGen + Int.toNat ⌈d / 3⌉ + 40 = seedGen + 42 := by
      subst hp
      field_simp (disch := first | assumption | positivity | linarith | (norm_num; done)) <;> ring
      omega

/-- The bound `B` may be raised. -/
theorem etiBy_mono {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (B B' : ℕ) (hB : B ≤ B')
    (h : ETIBy habitable distLy exogenousCiv ark B) :
    ETIBy habitable distLy exogenousCiv ark B' := by
      (
        obtain ⟨i, g, h1, h2⟩ := h
        unfold ETIBy
        exact ⟨i, g, by omega, h2⟩
      )

/-- A colony at the distance of Proxima Centauri, that is for `d = 424 / 100` (`106 / 25`
light-years), is spacefaring after 42 generations. -/
theorem proxima_arrival_le (d : ℚ) (seedGen : ℕ) (hp : d = 424 / 100) :
    arkArrivalGen seedGen d + 40 ≤ seedGen + 42 := by
      subst hp
      rw [arkArrivalGen]
      simp [proxima_bound]

/-- The keystone for Proxima Centauri in terms of `ETIBy`. -/
theorem etiBy_proxima {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (ark : Option (Fin N × ℕ)) (i₀ : Fin N) (seedGen : ℕ)
    (hp : distLy i₀ = 424 / 100) (hh : habitable i₀ = true)
    (ha : (∀ i, exogenousCiv i = false) → ark = some (i₀, seedGen)) :
    ETIBy habitable distLy exogenousCiv ark (seedGen + 42) := by exact etiBy_mono habitable distLy exogenousCiv ark _ _ (proxima_arrival_le _ seedGen hp) (etiBy_core habitable distLy exogenousCiv ark i₀ seedGen hh ha)

/-- The keystone for Proxima Centauri with the launch program of the keystone theorem. -/
theorem etiBy_proxima_launch {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (i₀ : Fin N) (seedGen : ℕ) (hp : distLy i₀ = 424 / 100)
    (hh : habitable i₀ = true) :
    ETIBy habitable distLy exogenousCiv
      (if ∀ j, ¬ exogenousCiv j then some (i₀, seedGen) else none) (seedGen + 42) := by exact etiBy_proxima habitable distLy exogenousCiv _ i₀ seedGen hp hh (empty_sky_launch exogenousCiv i₀ seedGen)

/-- The dichotomy for Proxima Centauri: 42 generations after launch at the latest. -/
theorem final_boss_proxima {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (i₀ : Fin N) (seedGen : ℕ) (hp : distLy i₀ = 424 / 100)
    (hh : habitable i₀ = true) :
    ∃ i g, g ≤ seedGen + 42 ∧
      HasSpacefaringETIAt habitable distLy exogenousCiv
        (if ∀ j, ¬ exogenousCiv j then some (i₀, seedGen) else none) g i := by apply etiBy_proxima_launch <;> assumption

/-- The seeded branch is exact: in an empty galaxy the seeded star hosts intelligence from
generation `arkArrivalGen + 40` on and not before, and no other star ever does. -/
theorem empty_galaxy_seeded_eti_iff {N : ℕ} (habitable : Fin N → Bool) (distLy : Fin N → ℚ)
    (exogenousCiv : Fin N → Bool) (i₀ i : Fin N) (seedGen g : ℕ)
    (h : ∀ j, exogenousCiv j = false) (hh : habitable i₀ = true) :
    HasSpacefaringETIAt habitable distLy exogenousCiv (some (i₀, seedGen)) g i ↔
      i = i₀ ∧ arkArrivalGen seedGen (distLy i₀) + 40 ≤ g := by
        constructor
        · intro h1
          refine ⟨?_, ?_⟩
          · (simp only [LegacyOfStars.GenesisAndGreatFilter.HasSpacefaringETIAt] at *; have hc0 := h i₀; have hc1 := h i; first | linarith | grind | nlinarith | (simp_all; done) | (simp at *; linarith) | (norm_num [LegacyOfStars.GenesisAndGreatFilter.HasSpacefaringETIAt, LegacyOfStars.GenesisAndGreatFilter.arkArrivalGen] at *; done))
          · (simp only [LegacyOfStars.GenesisAndGreatFilter.arkArrivalGen, LegacyOfStars.GenesisAndGreatFilter.HasSpacefaringETIAt] at *; have hc0 := h i₀; have hc1 := h i; first | linarith | grind | nlinarith | (simp_all; done) | (simp at *; linarith) | (norm_num [LegacyOfStars.GenesisAndGreatFilter.arkArrivalGen, LegacyOfStars.GenesisAndGreatFilter.HasSpacefaringETIAt] at *; done))
        · intro h1
          obtain ⟨h1a, h1b⟩ := h1
          subst h1a
          (simp only [LegacyOfStars.GenesisAndGreatFilter.HasSpacefaringETIAt, LegacyOfStars.GenesisAndGreatFilter.arkArrivalGen] at *; have hc0 := h i; first | linarith | grind | nlinarith | (simp_all; done) | (simp at *; linarith) | (norm_num [LegacyOfStars.GenesisAndGreatFilter.HasSpacefaringETIAt, LegacyOfStars.GenesisAndGreatFilter.arkArrivalGen] at *; done))

/-- What a mature colony does with its makers (`src/genesis_project.py:194-230`): it greets them, or
it sends a fleet. -/
inductive ColonyOutcome
  | ally | hostile
  deriving DecidableEq, Repr

/-- The coin of `_resolve`: `random.random() < 0.5` means hostile (`src/genesis_project.py:194`). -/
def outcomeProb : ColonyOutcome → ℚ
  | .ally => 1 / 2
  | .hostile => 1 / 2

/-- The generation in which Earth learns of the outcome, with the repaired greeting. -/
def outcomeArrivalGen (resolveGen : ℕ) (distLy : ℚ) : ColonyOutcome → ℕ
  | .ally => alliedReplyGen resolveGen distLy
  | .hostile => hostileFleetGen resolveGen distLy

/-- Each side of the coin has probability one half. -/
theorem outcomeProb_half (o : ColonyOutcome) : outcomeProb o = 1 / 2 := by
  simp only [outcomeProb]
  aesop (add safe outcomeProb)

/-- Every outcome reaches Earth after the decision. -/
theorem outcomeArrivalGen_after (r : ℕ) (d : ℚ) (o : ColonyOutcome) :
    r + 1 ≤ outcomeArrivalGen r d o := by
      have := @LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen
      simp only [LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen]
      rw [← LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen]
      rw [← LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen]
      rw [LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen]
      have := @LegacyOfStars.GenesisAndGreatFilter.alliedReplyGen_after
      have := @LegacyOfStars.GenesisAndGreatFilter.hostileFleetGen_after
      aesop (add safe LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen)

/-- The repaired greeting is causal. -/
theorem outcome_causal_ally (r : ℕ) (d : ℚ) :
    LightConeConsistent r (outcomeArrivalGen r d .ally) d := by exact (allied_reply_fix_light_cone_consistent r d).1

/-- The fleet is causal. -/
theorem outcome_causal_hostile (r : ℕ) (d : ℚ) :
    LightConeConsistent r (outcomeArrivalGen r d .hostile) d := by exact hostile_fleet_light_cone_consistent r d

/-- Causality for every outcome from the two cases. -/
theorem outcome_causal_aux (r : ℕ) (d : ℚ)
    (h₁ : LightConeConsistent r (outcomeArrivalGen r d .ally) d)
    (h₂ : LightConeConsistent r (outcomeArrivalGen r d .hostile) d) (o : ColonyOutcome) :
    LightConeConsistent r (outcomeArrivalGen r d o) d := by
      (
        have := @outcomeArrivalGen
        simp only [outcomeArrivalGen]
        rw [← outcomeArrivalGen]
        rw [← outcomeArrivalGen]
        rw [outcomeArrivalGen]
        have := @alliedReplyGen_after
        have := @hostileFleetGen_after
        aesop (add safe outcomeArrivalGen)
      )

/-- Every outcome reaches Earth causally. -/
theorem outcomeArrivalGen_causal (r : ℕ) (d : ℚ) (o : ColonyOutcome) :
    LightConeConsistent r (outcomeArrivalGen r d o) d := by exact outcome_causal_aux r d (outcome_causal_ally r d) (outcome_causal_hostile r d) o

/-- The coin is fair, and with the repaired greeting both outcomes reach Earth causally and after
the decision. -/
theorem colony_outcome_fair_and_causal (resolveGen : ℕ) (distLy : ℚ) (o : ColonyOutcome) :
    outcomeProb .ally + outcomeProb .hostile = 1 ∧ outcomeProb o = 1 / 2 ∧
      resolveGen < outcomeArrivalGen resolveGen distLy o ∧
      LightConeConsistent resolveGen (outcomeArrivalGen resolveGen distLy o) distLy := by
        (
          have h1 : LegacyOfStars.GenesisAndGreatFilter.outcomeProb LegacyOfStars.GenesisAndGreatFilter.ColonyOutcome.ally + LegacyOfStars.GenesisAndGreatFilter.outcomeProb LegacyOfStars.GenesisAndGreatFilter.ColonyOutcome.hostile = 1 := by
            cases o <;> first | rfl | decide | (norm_num [LegacyOfStars.GenesisAndGreatFilter.outcomeProb] at *; done) | (simp_all [LegacyOfStars.GenesisAndGreatFilter.outcomeProb]; done) | grind [LegacyOfStars.GenesisAndGreatFilter.outcomeProb]
          refine ⟨h1, ?_⟩
          have h11 : LegacyOfStars.GenesisAndGreatFilter.outcomeProb o = 1 / 2 := by
            exact LegacyOfStars.GenesisAndGreatFilter.outcomeProb_half o
          refine ⟨h11, ?_⟩
          have h12 : resolveGen < LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen resolveGen distLy o := by
            (
              have h1' := LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen_after resolveGen distLy o
              omega
            )
          refine ⟨h12, ?_⟩
          exact LegacyOfStars.GenesisAndGreatFilter.outcomeArrivalGen_causal resolveGen distLy o
        )

end LegacyOfStars.GenesisAndGreatFilter
