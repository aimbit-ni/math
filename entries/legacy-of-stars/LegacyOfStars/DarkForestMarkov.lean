-- SPDX-License-Identifier: MIT
import LegacyOfStars.Basic

/-!
# Dark forest: payoff game and Markov chain of strategies

Formal audit of `mikhashev/legacy-of-stars-2`, commit `ca8b95e0`.

* Game theory: `docs/design/cosmic_game_theory_analysis.md` §2–3 and appendix,
  `src/legacy_of_stars_v3.py:486-487, 2940, 2959`.
* Strategy drift: `src/civ_timeline.py:102-126, 358-371` (`generate_timeline`).

## Limits of the model

* `stepDist` describes the strategy **conditional on the survival** of the civilization. The
  extinction roll (`civ_timeline.py:347`) that precedes every drift roll is not modelled.
* The convergence theorems are asymptotic. The engine rolls only for
  `TIMELINE_HORIZON_YEARS = 5000`, that is 50 centuries. The theorem says nothing about the size of
  the `LBA` share over this period.
* `encounterPayoff` keeps `LR` invisible to `LA`, because `LA` does not broadcast and `LR` replies
  only to broadcasters. The matrix in the appendix of the document has `(VE + VX, 0)` there instead.
-/

namespace LegacyOfStars.DarkForestMarkov

/-! ## 1. Strategies, initial weights and payoffs -/

/-- The five cosmic strategies (`cosmic_game_theory_analysis.md` §3.1): listen, reply, broadcast,
annihilate, and broadcast as bait followed by annihilation. -/
inductive Strategy
  | L | LR | LB | LA | LBA
  deriving DecidableEq, Repr

/-- Initial weights of a living civilization (`legacy_of_stars_v3.py:486`). -/
def initPrior : Strategy → ℚ
  | .L => 10 / 100
  | .LB => 30 / 100
  | .LR => 40 / 100
  | .LA => 15 / 100
  | .LBA => 5 / 100

/-- Payoff for `self` in an encounter with `other`. `VE` is the value of existence, `VC` that of
contact and `VX` that of annihilation. -/
def encounterPayoff (VE VC VX : ℝ) (self other : Strategy) : ℝ :=
  match self with
  | .L => VE
  | .LR => match other with
    | .LB => VE + VC
    | .LBA => 0
    | _ => VE
  | .LB => match other with
    | .LB | .LR => VE + VC
    | .LA | .LBA => 0
    | .L => VE
  | .LA => match other with
    | .LB => VE + VX
    | _ => VE
  | .LBA => match other with
    | .LB | .LR => VE + VX
    | _ => VE

/-- Expected payoff of `self` against a population with the mixture `p`. -/
def expectedPayoff (VE VC VX : ℝ) (p : Strategy → ℝ) (self : Strategy) : ℝ :=
  p .L * encounterPayoff VE VC VX self .L + p .LR * encounterPayoff VE VC VX self .LR +
    p .LB * encounterPayoff VE VC VX self .LB + p .LA * encounterPayoff VE VC VX self .LA +
    p .LBA * encounterPayoff VE VC VX self .LBA

/-- Expected utility of an own broadcast (METI) following `cosmic_game_theory_analysis.md` §2.2. -/
def metiUtility (VE VC pAnn pReply : ℝ) : ℝ := (1 - pAnn) * VE + pReply * VC

/-- Greatest probability of a peaceful reply at first contact: initial weights times the reply caps
`0.95` for `LB` and `0.85` for `LR` (`legacy_of_stars_v3.py:2940, 2959`). -/
def maxPeacefulReplyProb : ℚ :=
  initPrior .LB * (95 / 100) + initPrior .LR * (85 / 100)

/-- No initial weight is negative. -/
theorem initPrior_nonneg (s : Strategy) : 0 ≤ initPrior s := by cases s <;> (norm_num [initPrior] at *; done)

/-- The initial weights sum to one. -/
theorem initPrior_sum_one :
    initPrior .L + initPrior .LR + initPrior .LB + initPrior .LA + initPrior .LBA = 1 := by
      (
        unfold initPrior
        ring
      )

/-- One fifth of the living civilizations is hostile at the start (`LA` or `LBA`). -/
theorem initPrior_hostile_eq_one_fifth : initPrior .LA + initPrior .LBA = 1 / 5 := by
  (
    unfold initPrior
    ring
  )

/-- **SETI paradox (Zaitsev).** Between civilizations that only listen or only reply, contact never
comes about, even if all of them are peaceful (`cosmic_game_theory_analysis.md` §1.2 and appendix;
strategies from `src/legacy_of_stars_v3.py:486`, drift in `src/civ_timeline.py:115`). -/
theorem zaitsev_seti_paradox_silent_equilibrium (VE VC VX : ℝ) (a b : Strategy)
    (ha : a ∈ ({.L, .LR} : Set Strategy)) (hb : b ∈ ({.L, .LR} : Set Strategy)) :
    encounterPayoff VE VC VX a b = VE := by cases a <;> cases b <;> first | rfl | decide | (norm_num [LegacyOfStars.DarkForestMarkov.encounterPayoff] at *; done) | (simp_all [LegacyOfStars.DarkForestMarkov.encounterPayoff]; done) | grind [LegacyOfStars.DarkForestMarkov.encounterPayoff]

/-- Listening pays `VE` times the total mass of the population. -/
theorem expectedPayoff_L_mass (VE VC VX : ℝ) (p : Strategy → ℝ) :
    expectedPayoff VE VC VX p .L = (p .L + p .LR + p .LB + p .LA + p .LBA) * VE := by
      simp only [expectedPayoff] at *
      simp only [encounterPayoff]
      ring1

/-- Listening pays exactly `VE` against every normalized population. -/
theorem expectedPayoff_L (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hsum : p .L + p .LR + p .LB + p .LA + p .LBA = 1) :
    expectedPayoff VE VC VX p .L = VE := by
      rw [expectedPayoff_L_mass]
      aesop (add safe expectedPayoff_L_mass)

/-- Broadcasting gains `VC` from broadcasters and repliers and loses `VE` to every predator. -/
theorem expectedPayoff_LB (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hsum : p .L + p .LR + p .LB + p .LA + p .LBA = 1) :
    expectedPayoff VE VC VX p .LB =
      VE + VC * (p .LB + p .LR) - VE * (p .LA + p .LBA) := by
        simp [expectedPayoff]
        grind [encounterPayoff]

/-- Replying gains `VC` from broadcasters and loses `VE` only to the bait `LBA`. -/
theorem expectedPayoff_LR (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hsum : p .L + p .LR + p .LB + p .LA + p .LBA = 1) :
    expectedPayoff VE VC VX p .LR = VE + VC * p .LB - VE * p .LBA := by
      simp only [expectedPayoff] at *
      grind [encounterPayoff]

/-- Under predator threat broadcasting pays less than `VE`. -/
theorem broadcast_lt_VE (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hsum : p .L + p .LR + p .LB + p .LA + p .LBA = 1)
    (hLB : VC * (p .LB + p .LR) < VE * (p .LA + p .LBA)) :
    expectedPayoff VE VC VX p .LB < VE := by
      (
        have h1 := expectedPayoff_LB VE VC VX p hsum
        linarith
      )

/-- Under bait threat replying pays less than `VE`. -/
theorem reply_lt_VE (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hsum : p .L + p .LR + p .LB + p .LA + p .LBA = 1)
    (hLR : VC * p .LB < VE * p .LBA) :
    expectedPayoff VE VC VX p .LR < VE := by
      (
        have h1 := expectedPayoff_LR VE VC VX p hsum
        linarith
      )

/-- Under predator threat listening is strictly better than broadcasting. -/
theorem silence_beats_broadcast (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hsum : p .L + p .LR + p .LB + p .LA + p .LBA = 1)
    (hLB : VC * (p .LB + p .LR) < VE * (p .LA + p .LBA)) :
    expectedPayoff VE VC VX p .LB < expectedPayoff VE VC VX p .L := by
      (
        have h1 := expectedPayoff_L VE VC VX p hsum
        have h2 := expectedPayoff_LB VE VC VX p hsum
        linarith
      )

/-- Under bait threat listening is strictly better than replying. -/
theorem silence_beats_reply (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hsum : p .L + p .LR + p .LB + p .LA + p .LBA = 1)
    (hLR : VC * p .LB < VE * p .LBA) :
    expectedPayoff VE VC VX p .LR < expectedPayoff VE VC VX p .L := by
      (
        have h1 := expectedPayoff_L VE VC VX p hsum
        have h2 := expectedPayoff_LR VE VC VX p hsum
        linarith
      )

/-- **Silence under predator threat.** If in the population `p` the expected loss to predators
outweighs the expected gain from contact, then listening is strictly better than broadcasting and
than replying (`cosmic_game_theory_analysis.md` §2.2, §3.2 and appendix; strategies from
`src/legacy_of_stars_v3.py:486` and `src/civ_timeline.py:115`).

The comparison concerns only the **peaceful** strategies. It does not hold against `LA`, see
`predation_weakly_beats_silence`. So the theorem does not show a Nash equilibrium of the full game
with five strategies. -/
theorem silence_is_nash_under_predator_threat (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hsum : p .L + p .LR + p .LB + p .LA + p .LBA = 1)
    (hLB : VC * (p .LB + p .LR) < VE * (p .LA + p .LBA))
    (hLR : VC * p .LB < VE * p .LBA) :
    expectedPayoff VE VC VX p .LB < expectedPayoff VE VC VX p .L ∧
      expectedPayoff VE VC VX p .LR < expectedPayoff VE VC VX p .L := by exact ⟨silence_beats_broadcast VE VC VX p hsum hLB, silence_beats_reply VE VC VX p hsum hLR⟩

/-- Limit of the previous theorem: if annihilation has a nonnegative value, then `LA` is at least as
good as listening against every population. -/
theorem predation_weakly_beats_silence (VE VC VX : ℝ) (p : Strategy → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hVX : 0 ≤ VX) :
    expectedPayoff VE VC VX p .L ≤ expectedPayoff VE VC VX p .LA := by
      simp only [expectedPayoff] at *
      simp only [encounterPayoff] at *
      have hc0 := hp Strategy.L
      have hc1 := hp Strategy.LR
      have hc2 := hp Strategy.LB
      have hc3 := hp Strategy.LA
      have hc4 := hp Strategy.LBA
      nlinarith

/-- Comparison of utilities without division. -/
theorem metiUtility_gt_iff (VE VC pAnn pReply : ℝ) :
    metiUtility VE VC pAnn pReply > VE ↔ VE * pAnn < pReply * VC := by
      constructor
      · intro h
        grind [LegacyOfStars.DarkForestMarkov.metiUtility]
      · intro h
        grind [LegacyOfStars.DarkForestMarkov.metiUtility]

/-- The comparison of quotients from the document without division. -/
theorem risk_ratio_lt_iff (VE VC pAnn pReply : ℝ) (hVC : 0 < VC) (hAnn : 0 < pAnn) :
    VE / VC < pReply / pAnn ↔ VE * pAnn < pReply * VC := by
      constructor
      · intro h
        exact (lt_div_iff₀ hAnn).mp ((lt_div_iff₀ hAnn).mpr ((div_lt_iff₀ hVC).mp ((div_lt_iff₀ hVC).mpr ((div_lt_div_iff₀ hVC hAnn).mp h))))
      · intro h
        (have h_den2 : (0 : ℝ) < pAnn := (by linear_combination hAnn); have h_den5 : (0 : ℝ) < VC := (by linear_combination hVC); have h_mul0 : (0 : ℝ) < -pAnn * VE + pReply * VC := (by linear_combination sub_pos.2 h); have h_id : pAnn * VC * (pReply / pAnn - VE / VC) = -pAnn * VE + pReply * VC := (by linear_combination pReply * VC * mul_inv_cancel₀ (ne_of_gt h_den2) - pAnn * VE * mul_inv_cancel₀ (ne_of_gt h_den5)); have h_mul : 0 < pAnn * VC * (pReply / pAnn - VE / VC) := (by linarith only [h_mul0, h_id]); exact sub_pos.1 ((mul_pos_iff_of_pos_left (by linear_combination mul_pos h_den2 h_den5)).1 h_mul))

/-- If broadcasting pays off, the inequality of the document holds. -/
theorem risk_ratio_of_meti_gt (VE VC pAnn pReply : ℝ) (hVC : 0 < VC) (hAnn : 0 < pAnn)
    (h : metiUtility VE VC pAnn pReply > VE) : VE / VC < pReply / pAnn := by exact (risk_ratio_lt_iff VE VC pAnn pReply hVC hAnn).mpr ((metiUtility_gt_iff VE VC pAnn pReply).mp h)

/-- If the inequality of the document holds, broadcasting pays off. -/
theorem meti_gt_of_risk_ratio (VE VC pAnn pReply : ℝ) (hVC : 0 < VC) (hAnn : 0 < pAnn)
    (h : VE / VC < pReply / pAnn) : metiUtility VE VC pAnn pReply > VE := by exact (metiUtility_gt_iff VE VC pAnn pReply).2 ((risk_ratio_lt_iff VE VC pAnn pReply hVC hAnn).1 h)

/-- **Broadcast inequality.** Broadcasting pays off exactly if `VE / VC < pReply / pAnn`. This is the
formula from `cosmic_game_theory_analysis.md` §2.2; `pReply` and `pAnn` correspond to the reply and
attack branches in `src/legacy_of_stars_v3.py:2911-2970`, the strategies behind them drift according
to `src/civ_timeline.py:358-371`. The sign of `VE` does not matter. -/
theorem mike_broadcast_risk_inequality_iff (VE VC pAnn pReply : ℝ)
    (hVC : 0 < VC) (hAnn : 0 < pAnn) :
    metiUtility VE VC pAnn pReply > VE ↔ VE / VC < pReply / pAnn := by
      (
        constructor
        · intro a
          exact LegacyOfStars.DarkForestMarkov.risk_ratio_of_meti_gt VE VC pAnn pReply hVC hAnn a
        · intro a
          exact LegacyOfStars.DarkForestMarkov.meti_gt_of_risk_ratio VE VC pAnn pReply hVC hAnn a
      )

/-- The upper bound for peaceful replies is exactly `5/8`. -/
theorem maxPeacefulReplyProb_eq : maxPeacefulReplyProb = 5 / 8 := by
  try simp only
  decide +kernel

/-- Without a risk of annihilation every broadcast with a positive chance of a reply pays off. -/
theorem meti_safe_with_backup_colonies (VE VC pReply : ℝ) (hVC : 0 < VC) (hR : 0 < pReply) :
    metiUtility VE VC 0 pReply > VE := by
      (
        unfold metiUtility
        nlinarith
      )

/-- **Blind METI in generation 1 misses the safety threshold.** Even with the reply caps of the
engine (`src/legacy_of_stars_v3.py:486, 2940, 2959`) the ratio of reply to annihilation is at most
`25/8` and thus below the threshold `5` of the risk calculator (`cosmic_game_theory_analysis.md`
§2.3, `risk_ratio > 5`). If colonies lower `pAnn` to `0`, broadcasting always pays off. The initial
weights hold before any drift according to `src/civ_timeline.py:358-371`. -/
theorem gen1_blind_meti_below_safety_threshold :
    maxPeacefulReplyProb = 5 / 8 ∧
      maxPeacefulReplyProb / (initPrior .LA + initPrior .LBA) = 25 / 8 ∧
      maxPeacefulReplyProb / (initPrior .LA + initPrior .LBA) < 5 ∧
      ∀ VE VC pReply : ℝ, 0 < VC → 0 < pReply → metiUtility VE VC 0 pReply > VE := by
        refine ⟨?_, ?_⟩
        · exact maxPeacefulReplyProb_eq
        · refine ⟨?_, ?_⟩
          · (rw [initPrior_hostile_eq_one_fifth]; (simp only [maxPeacefulReplyProb, initPrior, initPrior.match_1, Strategy.casesOn]; ring1))
          · refine ⟨?_, ?_⟩
            · (rw [initPrior_hostile_eq_one_fifth]; (simp only [maxPeacefulReplyProb, initPrior, initPrior.match_1, Strategy.casesOn]; linarith))
            · intro VE
              intro VC
              intro pReply
              intro h
              intro h1
              exact meti_safe_with_backup_colonies VE VC pReply h h1

/-! ## 2. The drift chain and its absorbing state `LBA` -/

/-- Transition of the strategy distribution in one century, conditional on survival
(`civ_timeline.py:358-371`). Ordinary drift has rate `3/200`, rare drift `1/400`. Because the rare
one stands in the `elif`, it counts for `LR` and `LB` only with the factor `197/200`, but for `LA`
(without neighbours) in full. `LBA` has neither neighbours nor a rare transition. -/
noncomputable def stepDist (μ : Strategy → ℝ) : Strategy → ℝ
  | .L => (197 / 200) * μ .L + (3 / 400) * μ .LR
  | .LR => (3 / 200) * μ .L + (78603 / 80000) * μ .LR + (3 / 200) * μ .LB + (1 / 400) * μ .LA
  | .LB => (3 / 400) * μ .LR + (78603 / 80000) * μ .LB
  | .LA => (197 / 80000) * μ .LR + (399 / 400) * μ .LA
  | .LBA => (197 / 80000) * μ .LB + μ .LBA

/-- `μ` is a probability distribution on the five strategies. -/
def IsProbDist (μ : Strategy → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ (μ .L + μ .LR + μ .LB + μ .LA + μ .LBA = 1)

/-- The distribution in which every civilization is an `LBA` predator. -/
noncomputable def diracLBA : Strategy → ℝ := fun s => if s = .LBA then 1 else 0

/-- `diracLBA` is a probability distribution. -/
theorem diracLBA_isProbDist : IsProbDist diracLBA := by
  try simp only [IsProbDist, diracLBA]
  (repeat' first | apply And.intro | rintro (_ | _ | _ | _ | _)) <;> first | rfl | (norm_num [IsProbDist, diracLBA]; done) | (simp_all [IsProbDist, diracLBA]; done)

/-- The pure `LBA` distribution no longer changes. -/
theorem lba_is_fixed_point : stepDist diracLBA = diracLBA := by
  apply funext
  intro x
  cases x <;> (simp_all [stepDist, diracLBA]; done)

/-- One step preserves nonnegativity. -/
theorem stepDist_nonneg (μ : Strategy → ℝ) (h : ∀ s, 0 ≤ μ s) (s : Strategy) :
    0 ≤ stepDist μ s := by
      simp only [stepDist] at *
      have hc0 := h s
      have hc1 := h Strategy.L
      have hc2 := h Strategy.LR
      have hc3 := h Strategy.LB
      have hc4 := h Strategy.LA
      have hc5 := h Strategy.LBA
      grind

/-- One step preserves the total mass. -/
theorem stepDist_sum (μ : Strategy → ℝ) :
    stepDist μ .L + stepDist μ .LR + stepDist μ .LB + stepDist μ .LA + stepDist μ .LBA =
      μ .L + μ .LR + μ .LB + μ .LA + μ .LBA := by
        (
          unfold stepDist
          ring
        )

/-- One step preserves the total mass one. -/
theorem stepDist_sum_one (μ : Strategy → ℝ) (h : μ .L + μ .LR + μ .LB + μ .LA + μ .LBA = 1) :
    stepDist μ .L + stepDist μ .LR + stepDist μ .LB + stepDist μ .LA + stepDist μ .LBA = 1 := by
      (
        have h1 := stepDist_sum μ
        linarith
      )

/-- One step maps distributions to distributions. -/
theorem stepDist_preserves_probDist (μ : Strategy → ℝ) (h : IsProbDist μ) :
    IsProbDist (stepDist μ) := by
      (
        unfold IsProbDist
        exact ⟨stepDist_nonneg μ h.1, stepDist_sum_one μ h.2⟩
      )

/-- The `LBA` share never decreases. -/
theorem lba_mass_monotone (μ : Strategy → ℝ) (h : ∀ s, 0 ≤ μ s) :
    μ .LBA ≤ (stepDist μ) .LBA := by
      simp only [LegacyOfStars.DarkForestMarkov.stepDist] at *
      have hc0 := h LegacyOfStars.DarkForestMarkov.Strategy.LBA
      first | linarith | nlinarith | grind | (simp_all; done)

/-- A fixed point agrees with its image in every component. -/
theorem stepDist_at (μ : Strategy → ℝ) (h : stepDist μ = μ) (s : Strategy) :
    stepDist μ s = μ s := by exact congrFun ‹_› ‹_›

/-- Component `L` of `stepDist`. -/
theorem stepDist_L (μ : Strategy → ℝ) :
    stepDist μ .L = (197 / 200) * μ .L + (3 / 400) * μ .LR := by
      (
        unfold stepDist
        ring
      )

/-- Component `LB` of `stepDist`. -/
theorem stepDist_LB (μ : Strategy → ℝ) :
    stepDist μ .LB = (3 / 400) * μ .LR + (78603 / 80000) * μ .LB := by rfl

/-- Component `LA` of `stepDist`. -/
theorem stepDist_LA (μ : Strategy → ℝ) :
    stepDist μ .LA = (197 / 80000) * μ .LR + (399 / 400) * μ .LA := by rfl

/-- Component `LBA` of `stepDist`. -/
theorem stepDist_LBA (μ : Strategy → ℝ) :
    stepDist μ .LBA = (197 / 80000) * μ .LB + μ .LBA := by rfl

/-- Fixed-point equation in the component `LBA`. -/
theorem stationary_eq_LBA (μ : Strategy → ℝ) (h : stepDist μ = μ) :
    (197 / 80000) * μ .LB + μ .LBA = μ .LBA := by exact congrFun h Strategy.LBA

/-- Fixed-point equation in the component `LB`. -/
theorem stationary_eq_LB (μ : Strategy → ℝ) (h : stepDist μ = μ) :
    (3 / 400) * μ .LR + (78603 / 80000) * μ .LB = μ .LB := by
      rw [← LegacyOfStars.DarkForestMarkov.stepDist_LB]
      exact congrFun h Strategy.LB

/-- Fixed-point equation in the component `L`. -/
theorem stationary_eq_L (μ : Strategy → ℝ) (h : stepDist μ = μ) :
    (197 / 200) * μ .L + (3 / 400) * μ .LR = μ .L := by exact congrFun h Strategy.L

/-- Fixed-point equation in the component `LA`. -/
theorem stationary_eq_LA (μ : Strategy → ℝ) (h : stepDist μ = μ) :
    (197 / 80000) * μ .LR + (399 / 400) * μ .LA = μ .LA := by
      rw [← LegacyOfStars.DarkForestMarkov.stepDist_LA]
      exact congrFun h Strategy.LA

/-- In a fixed point nothing flows from `LB` to `LBA` any more. -/
theorem stationary_flow_LBA (μ : Strategy → ℝ) (h : stepDist μ = μ) :
    (197 / 80000) * μ .LB = 0 := by linarith [LegacyOfStars.DarkForestMarkov.stationary_eq_LBA μ h]

/-- The linear system of the four fixed-point equations has only the zero solution. -/
theorem stationary_system_zero (l r b a : ℝ) (h1 : (197 / 80000) * b = 0)
    (h2 : (3 / 400) * r + (78603 / 80000) * b = b) (h3 : (197 / 200) * l + (3 / 400) * r = l)
    (h4 : (197 / 80000) * r + (399 / 400) * a = a) : b = 0 ∧ r = 0 ∧ l = 0 ∧ a = 0 := by
      refine ⟨?_, ?_⟩
      · linear_combination 80000/197 * h1
      · refine ⟨?_, ?_⟩
        · linear_combination 558800/591 * h1 + 400/3 * h2
        · refine ⟨?_, ?_⟩
          · linear_combination 279400/591 * h1 + 200/3 * h2 + -200/3 * h3
          · linear_combination 2794/3 * h1 + 394/3 * h2 + -400 * h4

/-- In a fixed point the share `LB` is zero. -/
theorem stationary_LB_zero (μ : Strategy → ℝ) (h : stepDist μ = μ) : μ .LB = 0 := by exact (stationary_system_zero _ _ _ _ (stationary_flow_LBA μ h) (stationary_eq_LB μ h) (stationary_eq_L μ h) (stationary_eq_LA μ h)).1

/-- In a fixed point the share `LR` is zero. -/
theorem stationary_LR_zero (μ : Strategy → ℝ) (h : stepDist μ = μ) : μ .LR = 0 := by linarith [stationary_eq_LB μ h, stationary_LB_zero μ h]

/-- In a fixed point the share `L` is zero. -/
theorem stationary_L_zero (μ : Strategy → ℝ) (h : stepDist μ = μ) : μ .L = 0 := by linarith [stationary_eq_L μ h, stationary_LR_zero μ h]

/-- In a fixed point the share `LA` is zero. -/
theorem stationary_LA_zero (μ : Strategy → ℝ) (h : stepDist μ = μ) : μ .LA = 0 := by linarith [stationary_eq_LA μ h, stationary_LR_zero μ h]

/-- In a fixed point all shares except `LBA` vanish. -/
theorem stationary_components_zero (μ : Strategy → ℝ) (h : stepDist μ = μ) :
    μ .LB = 0 ∧ μ .LR = 0 ∧ μ .L = 0 ∧ μ .LA = 0 := by exact ⟨stationary_LB_zero μ h, stationary_LR_zero μ h, stationary_L_zero μ h, stationary_LA_zero μ h⟩

/-- A distribution whose other shares vanish is `diracLBA`. -/
theorem eq_diracLBA_of_components (μ : Strategy → ℝ) (hL : μ .L = 0) (hLR : μ .LR = 0)
    (hLB : μ .LB = 0) (hLA : μ .LA = 0) (hLBA : μ .LBA = 1) : μ = diracLBA := by
      funext x
      cases x <;> (simp_all [diracLBA]; done)

/-- In a stationary distribution the share `LBA` is one. -/
theorem stationary_LBA_one (μ : Strategy → ℝ)
    (hs : μ .L + μ .LR + μ .LB + μ .LA + μ .LBA = 1) (h : stepDist μ = μ) : μ .LBA = 1 := by linarith [LegacyOfStars.DarkForestMarkov.stationary_L_zero μ h, LegacyOfStars.DarkForestMarkov.stationary_LR_zero μ h, LegacyOfStars.DarkForestMarkov.stationary_LB_zero μ h, LegacyOfStars.DarkForestMarkov.stationary_LA_zero μ h]

/-- Every stationary distribution is `diracLBA`. -/
theorem stationary_probDist_eq_diracLBA (μ : Strategy → ℝ) (hP : IsProbDist μ)
    (h : stepDist μ = μ) : μ = diracLBA := by exact eq_diracLBA_of_components μ (stationary_L_zero μ h) (stationary_LR_zero μ h) (stationary_LB_zero μ h) (stationary_LA_zero μ h) (stationary_LBA_one μ hP.2 h)

/-- A distribution is stationary exactly if it is `diracLBA`. -/
theorem stationary_distribution_iff_diracLBA (μ : Strategy → ℝ) :
    IsProbDist μ ∧ stepDist μ = μ ↔ μ = diracLBA := by
      constructor
      · intro h
        obtain ⟨ha, hb⟩ := h
        unfold LegacyOfStars.DarkForestMarkov.diracLBA LegacyOfStars.DarkForestMarkov.IsProbDist LegacyOfStars.DarkForestMarkov.stepDist at *
        obtain ⟨haa, hab⟩ := ha
        (have hc0 := haa LegacyOfStars.DarkForestMarkov.Strategy.L; have hc1 := haa LegacyOfStars.DarkForestMarkov.Strategy.LR; have hc2 := haa LegacyOfStars.DarkForestMarkov.Strategy.LB; have hc3 := haa LegacyOfStars.DarkForestMarkov.Strategy.LA; have hc4 := haa LegacyOfStars.DarkForestMarkov.Strategy.LBA; first | linarith | nlinarith | grind | (simp_all; done))
      · intro h
        refine ⟨?_, ?_⟩
        · subst h
          exact LegacyOfStars.DarkForestMarkov.diracLBA_isProbDist
        · subst h
          exact LegacyOfStars.DarkForestMarkov.lba_is_fixed_point

/-- **Unique stationary distribution.** The drift from `src/civ_timeline.py:115-126, 358-371` has
exactly one stationary distribution, namely 100 % `LBA`. This is the bait strategy from
`cosmic_game_theory_analysis.md` §3.1, with which only 5 % of the civilizations start according to
`src/legacy_of_stars_v3.py:486`. The first part names the distribution, the second part states
existence and uniqueness. -/
theorem unique_stationary_distribution_is_lba :
    (∀ μ : Strategy → ℝ, IsProbDist μ ∧ stepDist μ = μ ↔ μ = diracLBA) ∧
      ∃! μ : Strategy → ℝ, IsProbDist μ ∧ stepDist μ = μ := by simp [stationary_distribution_iff_diracLBA]

/-! ## 3. Contraction over three centuries and convergence -/

/-- Three centuries of drift: the shortest path from `L` or `LA` to `LBA` takes that long. -/
noncomputable def step3 (μ : Strategy → ℝ) : Strategy → ℝ := stepDist (stepDist (stepDist μ))

/-- Lower bound for the chance to end up in `LBA` within three centuries: the path
`LA → LR → LB → LBA`. -/
noncomputable def escapeFloor : ℝ := (1 / 400) * (3 / 400) * (197 / 80000)

/-- The exact value of the bound. -/
theorem escapeFloor_eq : escapeFloor = 591 / 12800000000 := by
  (
    unfold escapeFloor
    ring
  )

/-- The bound lies strictly between zero and one. -/
theorem escapeFloor_pos_and_lt_one : 0 < escapeFloor ∧ escapeFloor < 1 := by
  refine ⟨?_, ?_⟩
  · (simp only [escapeFloor]; linarith)
  · (simp only [escapeFloor]; linarith)

/-- Three steps preserve distributions. -/
theorem step3_preserves_probDist (μ : Strategy → ℝ) (h : IsProbDist μ) :
    IsProbDist (step3 μ) := by
      have h_inst := stepDist_preserves_probDist μ h
      exact stepDist_preserves_probDist (stepDist (stepDist μ)) (stepDist_preserves_probDist (stepDist μ) h_inst)

/-- Exact formula for the `LBA` share after three centuries. -/
theorem step3_lba_formula (μ : Strategy → ℝ) :
    (step3 μ) .LBA = μ .LBA + (1773 / 6400000000) * μ .L +
      (70094373 / 1280000000000) * μ .LR + (3716876146973 / 512000000000000) * μ .LB +
      (591 / 12800000000) * μ .LA := by
        simp only [step3]
        ring
        simp only [stepDist]
        ring1

/-- All four coefficients of the gain are at least `591 / 12800000000`. For `a` equality holds, so
its sign does not matter. -/
theorem increment_linear (l r b a : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (591 / 12800000000) * (l + r + b + a) ≤ (1773 / 6400000000) * l +
      (70094373 / 1280000000000) * r + (3716876146973 / 512000000000000) * b +
      (591 / 12800000000) * a := by exact by linarith

/-- The gain of `LBA` is at least `escapeFloor` times the remaining mass. -/
theorem step3_lba_increment (μ : Strategy → ℝ) (h : ∀ s, 0 ≤ μ s) :
    escapeFloor * (μ .L + μ .LR + μ .LB + μ .LA) ≤ (step3 μ) .LBA - μ .LBA := by
      rw [LegacyOfStars.DarkForestMarkov.step3_lba_formula μ]
      skip
      simp only [LegacyOfStars.DarkForestMarkov.escapeFloor] at *
      have hc0 := h LegacyOfStars.DarkForestMarkov.Strategy.L
      have hc1 := h LegacyOfStars.DarkForestMarkov.Strategy.LR
      have hc2 := h LegacyOfStars.DarkForestMarkov.Strategy.LB
      have hc3 := h LegacyOfStars.DarkForestMarkov.Strategy.LA
      have hc4 := h LegacyOfStars.DarkForestMarkov.Strategy.LBA
      linarith

/-- The mass outside `LBA` is `1 - μ .LBA`. -/
theorem non_lba_mass (μ : Strategy → ℝ) (h : IsProbDist μ) :
    μ .L + μ .LR + μ .LB + μ .LA = 1 - μ .LBA := by
      have h_1 := h.right
      linarith

/-- The gain of `LBA`, expressed by `1 - μ .LBA`. -/
theorem step3_lba_increment_gap (μ : Strategy → ℝ) (h : IsProbDist μ) :
    escapeFloor * (1 - μ .LBA) ≤ (step3 μ) .LBA - μ .LBA := by
      have h_2 := h.left
      rw [← non_lba_mass]
      · exact step3_lba_increment ‹_› ‹_›
      · aesop (add safe step3_lba_increment)

/-- Rearranging the gain into a contraction. -/
theorem gain_arith (e s m : ℝ) (h : e * (1 - m) ≤ s - m) :
    1 - s ≤ (1 - e) * (1 - m) := by exact by linarith

/-- Three centuries shrink the mass outside `LBA` at least by the factor `1 - escapeFloor`. -/
theorem step3_lba_gain (μ : Strategy → ℝ) (h : IsProbDist μ) :
    1 - (step3 μ) .LBA ≤ (1 - escapeFloor) * (1 - μ .LBA) := by exact gain_arith _ _ _ (step3_lba_increment_gap μ h)

/-- One more triple step is applied on the outside. -/
theorem iter_step3_succ (μ : Strategy → ℝ) (k : ℕ) :
    step3^[k + 1] μ = step3 (step3^[k] μ) := by exact Function.iterate_succ_apply' _ k μ

/-- A property preserved by `g` holds for all iterates. -/
theorem iterate_invariant (g : (Strategy → ℝ) → Strategy → ℝ) (P : (Strategy → ℝ) → Prop)
    (hg : ∀ ν, P ν → P (g ν)) (ν : Strategy → ℝ) (hν : P ν) (k : ℕ) : P (g^[k] ν) := by apply Function.Iterate.rec <;> assumption

/-- Any number of triple steps preserves distributions. -/
theorem iter_step3_preserves_probDist (μ : Strategy → ℝ) (h : IsProbDist μ) (k : ℕ) :
    IsProbDist (step3^[k] μ) := by
      apply LegacyOfStars.DarkForestMarkov.iterate_invariant
      · intro ν
        intro h1
        exact LegacyOfStars.DarkForestMarkov.step3_preserves_probDist ‹_› ‹_›
      · aesop (add safe LegacyOfStars.DarkForestMarkov.iterate_invariant)

/-- The `LBA` share is at most one if all shares are nonnegative and sum to one. -/
theorem lba_le_one_of_sum (μ : Strategy → ℝ) (h : ∀ s, 0 ≤ μ s)
    (hs : μ .L + μ .LR + μ .LB + μ .LA + μ .LBA = 1) : μ .LBA ≤ 1 := by
      have h_fc1 : 0 ≤ μ Strategy.L := h Strategy.L
      have h_fc2 : 0 ≤ μ Strategy.LR := h Strategy.LR
      have h_fc3 : 0 ≤ μ Strategy.LB := h Strategy.LB
      have h_fc4 : 0 ≤ μ Strategy.LA := h Strategy.LA
      linarith

/-- In a distribution the `LBA` share is at most one. -/
theorem lba_le_one (μ : Strategy → ℝ) (h : IsProbDist μ) : μ .LBA ≤ 1 := by exact lba_le_one_of_sum μ h.1 h.2

/-- One factor of the power is pulled to the front. -/
theorem pow_succ_mul_eq (r b : ℝ) (k : ℕ) : r ^ (k + 1) * b = r * (r ^ k * b) := by ring

/-- Monotonicity of multiplication by a nonnegative factor. -/
theorem le_mul_chain (r x y t : ℝ) (hr : 0 ≤ r) (hy : y ≤ r * x) (hx : x ≤ t) :
    y ≤ r * t := by
      have key0 : y ≤ r * x := le_of_eq_of_le (by ring1) (le_of_le_of_eq hy (by ring1))
      have key1 : r * x ≤ r * t := le_of_eq_of_le (by ring1) (le_of_le_of_eq (mul_le_mul_of_nonneg_left hx (show 0 ≤ r by positivity)) (by ring1))
      have goal' : y ≤ r * t := by linarith only [key0, key1]
      exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

/-- Chaining two geometric estimates. -/
theorem geometric_chain (r x y b : ℝ) (k : ℕ) (hr : 0 ≤ r) (hy : y ≤ r * x)
    (hx : x ≤ r ^ k * b) : y ≤ r ^ (k + 1) * b := by
      rw [pow_succ_mul_eq]
      apply le_mul_chain <;> assumption

/-- The contraction factor is nonnegative. -/
theorem one_sub_escapeFloor_nonneg : 0 ≤ 1 - escapeFloor := by
  (
    unfold escapeFloor
    positivity
  )

/-- Contraction from the `k`-th to the next triple step. -/
theorem iter_step3_gain (μ : Strategy → ℝ) (h : IsProbDist μ) (k : ℕ) :
    1 - (step3^[k + 1] μ) .LBA ≤ (1 - escapeFloor) * (1 - (step3^[k] μ) .LBA) := by
      rw [iter_step3_succ]
      exact gain_arith escapeFloor (step3 (step3^[k] μ) Strategy.LBA) (step3^[k] μ Strategy.LBA) (step3_lba_increment_gap (step3^[k] μ) (iter_step3_preserves_probDist μ h k))

/-- Induction step of the geometric estimate. -/
theorem decay_step (μ : Strategy → ℝ) (h : IsProbDist μ) (k : ℕ)
    (ih : 1 - (step3^[k] μ) .LBA ≤ (1 - escapeFloor) ^ k * (1 - μ .LBA)) :
    1 - (step3^[k + 1] μ) .LBA ≤ (1 - escapeFloor) ^ (k + 1) * (1 - μ .LBA) := by exact geometric_chain _ _ _ _ k one_sub_escapeFloor_nonneg (iter_step3_gain μ h k) ih

/-- Base case of the geometric estimate. -/
theorem decay_zero (μ : Strategy → ℝ) :
    1 - (step3^[0] μ) .LBA ≤ (1 - escapeFloor) ^ 0 * (1 - μ .LBA) := by simp

/-- Induction for a predicate on `ℕ`. -/
theorem nat_induction (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) :
    P k := by apply Nat.rec <;> assumption

/-- The geometric bound after `k` triple steps as a predicate. -/
def DecayAt (μ : Strategy → ℝ) (k : ℕ) : Prop :=
  1 - (step3^[k] μ) .LBA ≤ (1 - escapeFloor) ^ k * (1 - μ .LBA)

/-- The bound holds at the start. -/
theorem decayAt_zero (μ : Strategy → ℝ) : DecayAt μ 0 := by
  (
    unfold DecayAt
    exact decay_zero μ
  )

/-- The bound carries over to the next triple step. -/
theorem decayAt_succ (μ : Strategy → ℝ) (h : IsProbDist μ) (k : ℕ) (ih : DecayAt μ k) :
    DecayAt μ (k + 1) := by apply decay_step <;> assumption

/-- The bound holds after any number of triple steps. -/
theorem decayAt_all (μ : Strategy → ℝ) (h : IsProbDist μ) (k : ℕ) : DecayAt μ k := by
  apply nat_induction
  · apply decayAt_zero
  · apply decayAt_succ <;> assumption

/-- The mass outside `LBA` decays at least geometrically. -/
theorem iter_step3_non_lba_decay (μ : Strategy → ℝ) (k : ℕ) (h : IsProbDist μ) :
    1 - (step3^[k] μ) .LBA ≤ (1 - escapeFloor) ^ k * (1 - μ .LBA) := by apply decayAt_all <;> assumption

/-- The geometric bound tends to zero. -/
theorem decay_bound_tendsto_zero (c : ℝ) :
    Filter.Tendsto (fun k : ℕ => (1 - escapeFloor) ^ k * c) Filter.atTop (nhds 0) := by
      simp only [escapeFloor]
      ring
      have he : (c * 0 : ℝ) = 0 := by (simp; done)
      have ht := show Filter.Tendsto (fun x : ℕ => (c * (12799999409 / 12800000000) ^ x : ℝ)) Filter.atTop (nhds (c * 0 : ℝ)) from (show Filter.Tendsto (fun x : ℕ => (c : ℝ)) Filter.atTop (nhds (c : ℝ)) from tendsto_const_nhds).mul (show Filter.Tendsto (fun x : ℕ => ((12799999409 / 12800000000) ^ x : ℝ)) Filter.atTop (nhds (0 : ℝ)) from (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> norm_num)).comp Filter.tendsto_id)
      rw [he] at ht
      exact ht

/-- One minus a null sequence tends to one. -/
theorem one_sub_tendsto_one (g : ℕ → ℝ) (h0 : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => 1 - g k) Filter.atTop (nhds 1) := by
      have limit : Filter.Tendsto (fun (n : ℕ) => (1 - g n : ℝ)) (Filter.atTop : Filter ℕ) (nhds (1 - 0 : ℝ)) := Filter.Tendsto.comp (g := fun x : ℝ => (1 - x : ℝ)) (f := fun n => g n) (Continuous.tendsto (f := fun x : ℝ => (1 - x : ℝ)) (by fun_prop) (0 : ℝ)) h0
      exact limit.mono_right (le_of_eq (congrArg nhds (by simp)))

/-- Squeezing between a sequence that tends to one and the constant one. -/
theorem squeeze_to_one (f l : ℕ → ℝ) (hl : Filter.Tendsto l Filter.atTop (nhds 1))
    (hlf : ∀ k, l k ≤ f k) (hf : ∀ k, f k ≤ 1) :
    Filter.Tendsto f Filter.atTop (nhds 1) := by aesop (add safe tendsto_of_tendsto_of_tendsto_of_le_of_le)

/-- Rearranging the gap bound at `k` into a lower bound. -/
theorem lower_of_gap (f g : ℕ → ℝ) (k : ℕ) (hg : 1 - f k ≤ g k) : 1 - g k ≤ f k := by exact by linarith

/-- Squeezing: if `f` stays below 1 and `1 - f` is bounded by a null sequence, then `f → 1`. -/
theorem tendsto_one_of_gap (f g : ℕ → ℝ) (hf : ∀ k, f k ≤ 1) (hg : ∀ k, 1 - f k ≤ g k)
    (h0 : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 1) := by
      refine squeeze_to_one f (fun k => 1 - g k) (one_sub_tendsto_one g h0) ?_ hf
      intro k
      have h_fc1 : 1 - f k ≤ g k := hg k
      linarith

/-- Every iterated `LBA` share is at most one. -/
theorem iter_lba_le_one (μ : Strategy → ℝ) (h : IsProbDist μ) (k : ℕ) :
    (step3^[k] μ) .LBA ≤ 1 := by exact lba_le_one _ (iter_step3_preserves_probDist μ h k)

/-- The geometric bound as a sequence in `k`. -/
theorem iter_gap_bound (μ : Strategy → ℝ) (h : IsProbDist μ) (k : ℕ) :
    1 - (step3^[k] μ) .LBA ≤ (1 - escapeFloor) ^ k * (1 - μ .LBA) := by exact iter_step3_non_lba_decay μ k h

/-- **Convergence to the completely dark forest.** From every initial distribution, including the
one in `src/legacy_of_stars_v3.py:486`, the `LBA` share tends to 1 under the drift from
`src/civ_timeline.py:358-371`. This is the final state of the dark forest thesis from
`cosmic_game_theory_analysis.md` §3.2. The statement is asymptotic and conditional on survival. -/
theorem markov_converges_to_total_dark_forest (μ : Strategy → ℝ) (h : IsProbDist μ) :
    Filter.Tendsto (fun k : ℕ => (step3^[k] μ) .LBA) Filter.atTop (nhds 1) := by exact tendsto_one_of_gap _ _ (iter_lba_le_one μ h) (iter_gap_bound μ h) (decay_bound_tendsto_zero _)

/-! ## 4. Repair: a rare way back `LBA → LB` -/

/-- The drift from `stepDist`, extended by the rare transition `LBA → LB` with rate `1/400`. As for
`LA`, it counts in full, because `LBA` has no ordinary neighbours. -/
noncomputable def stepDistReversible (μ : Strategy → ℝ) : Strategy → ℝ
  | .L => (197 / 200) * μ .L + (3 / 400) * μ .LR
  | .LR => (3 / 200) * μ .L + (78603 / 80000) * μ .LR + (3 / 200) * μ .LB + (1 / 400) * μ .LA
  | .LB => (3 / 400) * μ .LR + (78603 / 80000) * μ .LB + (1 / 400) * μ .LBA
  | .LA => (197 / 80000) * μ .LR + (399 / 400) * μ .LA
  | .LBA => (197 / 80000) * μ .LB + (399 / 400) * μ .LBA

/-- Stationary distribution of the repaired chain. -/
noncomputable def π_rev : Strategy → ℝ
  | .L => 200 / 1391
  | .LR => 400 / 1391
  | .LB => 200 / 1391
  | .LA => 394 / 1391
  | .LBA => 197 / 1391

/-- One step of the repaired drift preserves nonnegativity. -/
theorem stepDistReversible_nonneg (μ : Strategy → ℝ) (h : ∀ s, 0 ≤ μ s) (s : Strategy) :
    0 ≤ stepDistReversible μ s := by cases s <;> first | rfl | decide | (norm_num [LegacyOfStars.DarkForestMarkov.stepDistReversible] at *; done) | (simp_all [LegacyOfStars.DarkForestMarkov.stepDistReversible]; done) | grind [LegacyOfStars.DarkForestMarkov.stepDistReversible]

/-- One step of the repaired drift preserves the total mass one. -/
theorem stepDistReversible_sum_one (μ : Strategy → ℝ)
    (h : μ .L + μ .LR + μ .LB + μ .LA + μ .LBA = 1) :
    stepDistReversible μ .L + stepDistReversible μ .LR + stepDistReversible μ .LB +
      stepDistReversible μ .LA + stepDistReversible μ .LBA = 1 := by
        (
          unfold LegacyOfStars.DarkForestMarkov.stepDistReversible
          exact by linarith
        )

/-- The repaired drift also maps distributions to distributions. -/
theorem stepDistReversible_preserves_probDist (μ : Strategy → ℝ) (h : IsProbDist μ) :
    IsProbDist (stepDistReversible μ) := by
      (
        unfold IsProbDist
        exact ⟨stepDistReversible_nonneg μ h.1, stepDistReversible_sum_one μ h.2⟩
      )

/-- With the way back, the share `1/400` leaves the pure `LBA` state per century. -/
theorem stepDistReversible_diracLBA_lba : stepDistReversible diracLBA .LBA = 399 / 400 := by simp_all [stepDistReversible, diracLBA]

/-- `diracLBA` gives `LBA` the mass one. -/
theorem diracLBA_lba : diracLBA .LBA = 1 := by simp [diracLBA]

/-- Functions that differ in one component are different. -/
theorem ne_of_component_ne (f g : Strategy → ℝ) (s : Strategy) (h : f s ≠ g s) : f ≠ g := by
  intro h1
  subst h1
  exact h (Eq.refl (f s))

/-- The `LBA` mass of `diracLBA` changes with the way back. -/
theorem reversible_lba_changes :
    stepDistReversible diracLBA .LBA ≠ diracLBA .LBA := by linarith [stepDistReversible_diracLBA_lba, diracLBA_lba]

/-- With the way back, the pure `LBA` state is no longer stationary. -/
theorem diracLBA_not_stationary_when_reversible :
    stepDistReversible diracLBA ≠ diracLBA := by exact ne_of_component_ne _ _ _ reversible_lba_changes

/-- `π_rev` is a probability distribution. -/
theorem π_rev_isProbDist : IsProbDist π_rev := by
  try simp only [IsProbDist, π_rev]
  (repeat' first | apply And.intro | rintro (_ | _ | _ | _ | _)) <;> (norm_num [IsProbDist, π_rev]; done)

/-- `π_rev` is a fixed point of the repaired drift. -/
theorem π_rev_stationary : stepDistReversible π_rev = π_rev := by
  (
    unfold stepDistReversible π_rev
    ring
  )

/-- All shares of `π_rev` are positive. -/
theorem π_rev_pos (s : Strategy) : 0 < π_rev s := by cases s <;> (norm_num [π_rev] at *; done)

/-- The peaceful strategies form the majority in `π_rev`. -/
theorem π_rev_peaceful : π_rev .L + π_rev .LR + π_rev .LB > 1 / 2 := by
  (
    unfold π_rev
    nlinarith
  )

/-- **Repair.** If `RARE_STRATEGY_TRANSITIONS` (`src/civ_timeline.py:122-126`) is extended by
`LBA → LB`, there is a stationary distribution with positive shares everywhere, in which the
peaceful strategies from `cosmic_game_theory_analysis.md` §3.1 form the majority with `800/1391`. At
the start they make up 80 % according to `src/legacy_of_stars_v3.py:486`. -/
theorem reversible_peaceful_majority :
    IsProbDist π_rev ∧ stepDistReversible π_rev = π_rev ∧ (∀ s, 0 < π_rev s) ∧
      π_rev .L + π_rev .LR + π_rev .LB > 1 / 2 := by exact ⟨π_rev_isProbDist, π_rev_stationary, π_rev_pos, π_rev_peaceful⟩

end LegacyOfStars.DarkForestMarkov
