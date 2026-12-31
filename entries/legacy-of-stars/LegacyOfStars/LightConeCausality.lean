-- SPDX-License-Identifier: MIT
import LegacyOfStars.Basic

/-!
# Light-cone causality in Legacy of Stars

Formal audit of the spacetime bookkeeping in `mikhashev/legacy-of-stars-2` at commit `ca8b95e0`.

Units are years and light-years, so light has speed `1`. Earth sits at position `0` and the other
civilization at distance `d`. Years are integers, as in the engine, except for fleet travel times,
which are real numbers. All statements are about these models. The docstrings name the upstream lines
each model abstracts.
-/

namespace LegacyOfStars.LightConeCausality

/-! ## 1. Relativistic frames -/

/-- The year of the light that reaches Earth in year `t` (`src/civ_timeline.py:11`,
`src/legacy_of_stars_v3.py:588-590`). -/
def observedYear (t d : ℤ) : ℤ := t - d

/-- The year in which a message sent in year `t` is read (`src/civ_timeline.py:12`,
`src/legacy_of_stars_v3.py:2812`). -/
def receiptYear (t d : ℤ) : ℤ := t + d

/-- The year in which the answer to a message sent in year `t` reaches Earth
(`src/civ_timeline.py:13`, `src/legacy_of_stars_v3.py:2817`). -/
def replyArrivalYear (t d : ℤ) : ℤ := t + 2 * d

/-- Arrival time of a fleet launched on receipt of our message: the message travels at light speed,
the fleet returns at `β` times light speed (`src/legacy_of_stars_v3.py:1459-1462`, before rounding
up to generations). The quotient `d / β` is Mathlib's total division, so `d / 0 = 0` when `β = 0`.
Every theorem that draws a physical conclusion for a variable speed assumes `0 < β`, and the fixed
speeds are positive. Only the algebraic identity `fleetArrivalTime_sub_launch_light` holds for all
`β`, including this convention. -/
noncomputable def fleetArrivalTime (t d β : ℝ) : ℝ := t + d + d / β

/-- The frames of `src/civ_timeline.py:11-13` are strictly ordered for every positive distance:
observation, present, receipt, reply. -/
theorem frame_ordering (t d : ℤ) (hd : 0 < d) :
    observedYear t d < t ∧ t < receiptYear t d ∧ receiptYear t d < replyArrivalYear t d := by
  refine ⟨?_, ?_⟩
  · (simp only [observedYear]; linarith)
  · refine ⟨?_, ?_⟩
    · refine sub_pos.mp (Int.pos_of_mul_pos_left (Int.pos_of_mul_pos_left (Int.pos_of_mul_pos_left (Int.pos_of_mul_pos_left ?_ hd) hd) hd) hd)
      refine Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.pos_of_mul_pos_left ?_ hd) hd) hd) hd) hd
      simp_all [receiptYear]
    · refine sub_pos.mp (Int.pos_of_mul_pos_left (Int.pos_of_mul_pos_left (Int.pos_of_mul_pos_left (Int.pos_of_mul_pos_left ?_ hd) hd) hd) hd)
      refine Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.pos_of_mul_pos_left ?_ hd) hd) hd) hd) hd
      simp_all [replyArrivalYear, receiptYear]

/-- What we see in the year the reply arrives is exactly the year our message was read
(`src/civ_timeline.py:11-13`). -/
theorem observedYear_replyArrivalYear (t d : ℤ) :
    observedYear (replyArrivalYear t d) d = receiptYear t d := by
  simp only [observedYear, replyArrivalYear, receiptYear]
  ring1

/-- The reader of our message is `2 * d` years older than the civilization we see when we send it
(`src/civ_timeline.py:11-12`). -/
theorem receiptYear_sub_observedYear (t d : ℤ) :
    receiptYear t d - observedYear t d = 2 * d := by
  (
    unfold receiptYear observedYear
    omega
  )

/-- A slower-than-light trip of length `d` takes more than `d` years. -/
theorem distance_lt_travel_time (d β : ℝ) (hd : 0 < d) (hβ : 0 < β) (hβ1 : β < 1) : d < d / β := by
  exact (lt_div_iff₀ hβ).2 (mul_lt_of_lt_one_right hd hβ1)

/-- The time between the launch light and the fleet is the fleet's delay against light. -/
theorem fleetArrivalTime_sub_launch_light (t d β : ℝ) :
    fleetArrivalTime t d β - (t + 2 * d) = d / β - d := by
  (
    unfold fleetArrivalTime
    ring
  )

/-- A slower-than-light fleet always arrives after the light of its own launch
(`src/legacy_of_stars_v3.py:1449-1462`). -/
theorem subluminal_fleet_after_launch_light (t d β : ℝ) (hd : 0 < d) (hβ : 0 < β) (hβ1 : β < 1) :
    t + 2 * d < fleetArrivalTime t d β := by
  have := @distance_lt_travel_time
  have := @fleetArrivalTime_sub_launch_light
  grind (splits := 4) (ematch := 3)

/-- At the engine's `FLEET_SPEED_C = 0.10` (`src/legacy_of_stars_v3.py:1449`) the fleet arrives
`11 * d` years after our message was sent. -/
theorem fleetArrivalTime_tenth (t d : ℝ) : fleetArrivalTime t d (1 / 10) = t + 11 * d := by
  (
    unfold fleetArrivalTime
    ring
  )

/-- The same round trip at the laser-sail speed `0.175` of `src/passive_leakage.py:24`. -/
theorem fleetArrivalTime_laser_sail (t d : ℝ) :
    fleetArrivalTime t d (7 / 40) = t + 47 / 7 * d := by
  (
    unfold fleetArrivalTime
    ring
  )

/-- The same round trip at the fusion speed `0.12` of `src/passive_leakage.py:25`. -/
theorem fleetArrivalTime_fusion (t d : ℝ) :
    fleetArrivalTime t d (3 / 25) = t + 28 / 3 * d := by
  (
    unfold fleetArrivalTime
    ring
  )

/-- Between the arrival of the launch light and the arrival of the `0.1c` fleet Earth has exactly
`9 * d` years to prepare (`src/legacy_of_stars_v3.py:1449-1462`). -/
theorem fleet_preparation_lead (t d : ℝ) :
    fleetArrivalTime t d (1 / 10) - (t + 2 * d) = 9 * d := by
  (
    unfold fleetArrivalTime
    ring
  )

/-! ## 2. Ghost civilizations and contact windows -/

/-- A civilization that exists from year `origin` until it dies in year `died`. -/
structure CivHistory where
  origin : ℤ
  died : ℤ
  h_valid : origin < died

/-- The number of years a civilization exists. -/
def CivHistory.lifetime (c : CivHistory) : ℤ := c.died - c.origin

/-- The civilization is alive in year `y`. As in `CivTimeline.state_at` (`src/civ_timeline.py:232`),
it exists from its origin year on and is dead from its death year on. -/
def CivHistory.aliveAt (c : CivHistory) (y : ℤ) : Prop := c.origin ≤ y ∧ y < c.died

/-- Every civilization has a positive lifetime. -/
theorem lifetime_pos (c : CivHistory) : 0 < c.lifetime := by
  cases c
  simp only [CivHistory.lifetime] at *
  grind

/-- **Phantom civilizations.** In the whole window between the death (or the first light, if that
comes later) and the arrival of the last light, Earth's telescopes show a living civilization that
is already dead and that no message sent now can reach
(`src/legacy_of_stars_v3.py:592-600`, `src/civ_timeline.py:11-13`). -/
theorem phantom_civilization_window (c : CivHistory) (d t : ℤ) (hd : 0 < d)
    (h1 : max (c.origin + d) c.died ≤ t) (h2 : t < c.died + d) :
    c.aliveAt (observedYear t d) ∧ ¬ c.aliveAt t ∧ ¬ c.aliveAt (receiptYear t d) := by
  refine ⟨?_, ?_⟩
  · (cases c; simp only [LegacyOfStars.LightConeCausality.CivHistory.aliveAt, LegacyOfStars.LightConeCausality.observedYear, LegacyOfStars.LightConeCausality.CivHistory.mk.injEq] at *; first | rfl | grind | ring | omega | (constructor <;> first | ring | omega | grind) | congr 1 <;> ring | (simp_all; done))
  · refine ⟨?_, ?_⟩
    · intro h
      (cases c; simp only [LegacyOfStars.LightConeCausality.CivHistory.aliveAt, LegacyOfStars.LightConeCausality.CivHistory.mk.injEq] at *; first | rfl | grind | ring | omega | (constructor <;> first | ring | omega | grind) | congr 1 <;> ring | (simp_all; done))
    · intro h
      (cases c; simp only [LegacyOfStars.LightConeCausality.CivHistory.aliveAt, LegacyOfStars.LightConeCausality.receiptYear, LegacyOfStars.LightConeCausality.CivHistory.mk.injEq] at *; first | rfl | grind | ring | omega | (constructor <;> first | ring | omega | grind) | congr 1 <;> ring | (simp_all; done))

/-- The phantom window of `phantom_civilization_window` is never empty: every civilization at a
positive distance is a phantom in some year. -/
theorem phantom_window_nonempty (c : CivHistory) (d : ℤ) (hd : 0 < d) :
    ∃ t : ℤ, max (c.origin + d) c.died ≤ t ∧ t < c.died + d := by
  have c_1 := c.h_valid
  exact ⟨max (c.origin + d) c.died, ⟨by omega, by omega⟩⟩

/-- **Short-lived civilizations are never seen while they exist.** If a civilization lives at most
`d` years, there is no year in which Earth sees it alive and it is alive
(`src/legacy_of_stars_v3.py:588-600`). -/
theorem short_lived_always_dead_on_first_sight (c : CivHistory) (d : ℤ) (h : c.lifetime ≤ d) :
    ∀ t : ℤ, ¬ (c.aliveAt (observedYear t d) ∧ c.aliveAt t) := by
  cases c
  simp only [CivHistory.lifetime, CivHistory.aliveAt, observedYear] at *
  grind

/-- If a civilization lives at most `d` years, it is dead by the year its first light reaches
Earth. -/
theorem short_lived_dead_at_first_light (c : CivHistory) (d : ℤ) (h : c.lifetime ≤ d) :
    c.died ≤ c.origin + d := by
  cases c
  simp only [CivHistory.lifetime] at *
  grind

/-- A civilization that lives longer than `d` years is alive in the year its first light reaches
Earth. -/
theorem alive_at_first_light (c : CivHistory) (d : ℤ) (hd : 0 ≤ d) (h : d < c.lifetime) :
    c.aliveAt (observedYear (c.origin + d) d) ∧ c.aliveAt (c.origin + d) := by
  refine ⟨?_, ?_⟩
  · (cases c; simp only [CivHistory.aliveAt, observedYear] at *; grind)
  · (cases c; simp only [CivHistory.aliveAt, CivHistory.lifetime] at *; grind)

/-- The bound in `short_lived_always_dead_on_first_sight` is sharp: a civilization that lives longer
than `d` years is seen alive while it is alive in some year. -/
theorem seen_while_alive_of_long_lifetime (c : CivHistory) (d : ℤ) (hd : 0 ≤ d)
    (h : d < c.lifetime) :
    ∃ t : ℤ, c.aliveAt (observedYear t d) ∧ c.aliveAt t := by
  exact ⟨_, (alive_at_first_light c d hd h).1, (alive_at_first_light c d hd h).2⟩

/-- **Dialogue needs a lifetime above `2 * d`.** If Earth answers a civilization it can see, and that
civilization is still alive to read the answer, it lives strictly longer than `2 * d` years
(`src/civ_timeline.py:11-12`, `src/legacy_of_stars_v3.py:2810-2813`). -/
theorem reactive_dialogue_requires_lifetime_gt_two_d (c : CivHistory) (d t_send : ℤ)
    (hseen : c.aliveAt (observedYear t_send d)) (hread : c.aliveAt (receiptYear t_send d)) :
    2 * d < c.lifetime := by
  cases c
  simp only [CivHistory.lifetime, CivHistory.aliveAt, observedYear, receiptYear] at *
  grind

/-- An answer sent on the first light is read between birth and death if the lifetime exceeds
`2 * d`. -/
theorem answer_at_first_light_bounds (c : CivHistory) (d : ℤ) (hd : 0 ≤ d)
    (h : 2 * d < c.lifetime) :
    c.origin ≤ receiptYear (c.origin + d) d ∧ receiptYear (c.origin + d) d < c.died := by
  refine ⟨?_, ?_⟩
  · (cases c; simp only [receiptYear] at *; grind)
  · (cases c; simp only [receiptYear, CivHistory.lifetime] at *; grind)

/-- A civilization that lives longer than `2 * d` years is seen alive in its first light. -/
theorem seen_at_first_light (c : CivHistory) (d : ℤ) (hd : 0 ≤ d) (h : 2 * d < c.lifetime) :
    c.aliveAt (observedYear (c.origin + d) d) := by
  exact (alive_at_first_light c d hd (by omega)).1

/-- A civilization that lives longer than `2 * d` years is alive when an answer sent on its first
light arrives. -/
theorem alive_when_answer_arrives (c : CivHistory) (d : ℤ) (hd : 0 ≤ d)
    (h : 2 * d < c.lifetime) :
    c.aliveAt (receiptYear (c.origin + d) d) := by
  (
    unfold CivHistory.aliveAt
    exact ⟨(answer_at_first_light_bounds c d hd h).1, (answer_at_first_light_bounds c d hd h).2⟩
  )

/-- A civilization that lives longer than `2 * d` years can read an answer sent on its first light. -/
theorem answer_at_first_light_is_read (c : CivHistory) (d : ℤ) (hd : 0 ≤ d)
    (h : 2 * d < c.lifetime) :
    c.aliveAt (observedYear (c.origin + d) d) ∧ c.aliveAt (receiptYear (c.origin + d) d) := by
  exact ⟨(alive_at_first_light c d hd (by omega)).1, alive_when_answer_arrives c d hd h⟩

/-- The bound `2 * d` is sharp: every longer-lived civilization can be answered in some year. -/
theorem reactive_dialogue_possible_of_lifetime_gt_two_d (c : CivHistory) (d : ℤ) (hd : 0 ≤ d)
    (h : 2 * d < c.lifetime) :
    ∃ t_send : ℤ, c.aliveAt (observedYear t_send d) ∧ c.aliveAt (receiptYear t_send d) := by
  exact ⟨_, (alive_at_first_light c d hd (by omega)).1, alive_when_answer_arrives c d hd h⟩

/-- For the WOW! source at `1800` light-years (`src/wow_signal_event.py:31-59`): a civilization that
lives at most `3600` years and is seen in `1977` cannot read a reply sent in `1977`. -/
theorem wow_reply_unread_of_lifetime_le_3600 (c : CivHistory) (h : c.lifetime ≤ 3600)
    (hseen : c.aliveAt (observedYear 1977 1800)) :
    ¬ c.aliveAt (receiptYear 1977 1800) := by
  cases c
  simp only [CivHistory.lifetime, CivHistory.aliveAt, observedYear, receiptYear] at *
  grind

/-- The silent-year count of `observed_silent_years` (`src/legacy_of_stars_v3.py:602-615`), without
its `max(0, _)` clamp, is not negative once the death is observable. -/
theorem observed_silent_years_nonneg (c : CivHistory) (t d : ℤ) (h : c.died ≤ observedYear t d) :
    0 ≤ observedYear t d - c.died := by
  exact by omega

/-! ## 3. Bug 1: fleets are detected before their launch light arrives -/

/-- An event at distance `eventX` in year `eventT` can be known on Earth in year `earthT` only if its
light has arrived. -/
def causallyObservableFromEarth (eventX eventT earthT : ℤ) : Prop :=
  eventX ≥ 0 ∧ eventT + eventX ≤ earthT

/-- A launch triggered by the receipt of our message is observable on Earth exactly from the reply
arrival year on (`src/legacy_of_stars_v3.py:2810-2817`). -/
theorem causallyObservableFromEarth_iff (t_send d earthT : ℤ) (hd : 0 ≤ d) :
    causallyObservableFromEarth d (receiptYear t_send d) earthT ↔
      replyArrivalYear t_send d ≤ earthT := by
  constructor
  · grind [replyArrivalYear, causallyObservableFromEarth, receiptYear]
  · grind [causallyObservableFromEarth, receiptYear, replyArrivalYear]

/-- **Superluminal detection.** The engine reports `HOSTILE FLEET DETECTED` in the turn the message
is sent (`src/legacy_of_stars_v3.py:2886-2911`). The launch it reports lies outside Earth's past
light cone at that time. -/
theorem retaliatory_launch_unobservable_at_send (t_send d : ℤ) (hd : 0 < d) :
    ¬ causallyObservableFromEarth d (receiptYear t_send d) t_send := by
  grind [causallyObservableFromEarth, receiptYear]

/-- The two civilizations that answer with a friendly message: an honest broadcaster (`LB`) and a
deceptive one with `deception > 3/5` (`LBA`, `src/legacy_of_stars_v3.py:2913-2925`). -/
inductive ReplyStrategy where
  | LB
  | LBA_HighDeception
  deriving DecidableEq

/-- Attack warnings registered in the turn the message is sent. The `LBA` branch calls
`_schedule_attack` at once (`src/legacy_of_stars_v3.py:2919`), which appends to
`pending_attack_warnings`; the `LB` branch does not. The length of that list is shown to the player
(`src/ai_strategic_advisor.py:85-86`). -/
def threatsCountBuggy : ReplyStrategy → ℕ
  | .LB => 0
  | .LBA_HighDeception => 1

/-- The first year in which the launch light of the fleet is on Earth. -/
def launchDetectYear (t_send d : ℤ) : ℤ := replyArrivalYear t_send d

/-- Warnings visible in year `t` if each launch is shown only once its light has arrived. -/
def visibleThreatsFixed (s : ReplyStrategy) (t_send d t : ℤ) : ℕ :=
  match s with
  | .LB => 0
  | .LBA_HighDeception => if launchDetectYear t_send d ≤ t then 1 else 0

/-- **The trap gives itself away.** The number of registered warnings already tells the bait trap
from a friendly broadcaster when the message is sent (`src/legacy_of_stars_v3.py:2913-2963`). -/
theorem buggy_threat_count_exposes_trap :
    threatsCountBuggy .LB ≠ threatsCountBuggy .LBA_HighDeception := by
  simp [threatsCountBuggy]

/-- The repaired queue shows the trap's fleet exactly from the detection year on. -/
theorem visibleThreatsFixed_eq_one_iff (t_send d t : ℤ) :
    visibleThreatsFixed .LBA_HighDeception t_send d t = 1 ↔ launchDetectYear t_send d ≤ t := by
  constructor
  · grind [visibleThreatsFixed]
  · grind [visibleThreatsFixed, launchDetectYear]

/-- The launch is observable on Earth exactly from the detection year on. -/
theorem launch_observable_iff_detectYear_le (t_send d t : ℤ) (hd : 0 ≤ d) :
    causallyObservableFromEarth d (receiptYear t_send d) t ↔ launchDetectYear t_send d ≤ t := by
  apply causallyObservableFromEarth_iff <;> assumption

/-- The detection year of the repaired queue is the first causally possible one. -/
theorem visibleThreatsFixed_iff_observable (t_send d t : ℤ) (hd : 0 ≤ d) :
    visibleThreatsFixed .LBA_HighDeception t_send d t = 1 ↔
      causallyObservableFromEarth d (receiptYear t_send d) t := by
  constructor
  · intro h
    refine (causallyObservableFromEarth_iff t_send d t hd).mpr (not_lt.mp (not_lt.mpr (sub_nonneg.mp (not_lt.mp ?_))))
    · grind [visibleThreatsFixed, launchDetectYear]
  · intro h
    exact (visibleThreatsFixed_eq_one_iff t_send d t).mpr ((launch_observable_iff_detectYear_le t_send d t hd).mp h)

/-- **The repaired queue keeps the trap hidden.** Before the launch light arrives, no strategy shows
a warning (repair of `src/legacy_of_stars_v3.py:2917-2963`). -/
theorem fixed_threat_count_hides_trap (s : ReplyStrategy) (t_send d t : ℤ)
    (ht : t < t_send + 2 * d) :
    visibleThreatsFixed s t_send d t = 0 := by
      (
        unfold LegacyOfStars.LightConeCausality.visibleThreatsFixed
        unfold LegacyOfStars.LightConeCausality.launchDetectYear
        unfold LegacyOfStars.LightConeCausality.replyArrivalYear
        grind
      )

/-- From the arrival of the launch light on, the repaired queue shows the fleet. -/
theorem fixed_threat_count_warns (t_send d t : ℤ) (ht : t_send + 2 * d ≤ t) :
    visibleThreatsFixed .LBA_HighDeception t_send d t = 1 := by
  apply if_pos <;> assumption

/-- The detection year as a real number. -/
theorem launchDetectYear_cast (t_send d : ℤ) :
    (launchDetectYear t_send d : ℝ) = (t_send : ℝ) + 2 * (d : ℝ) := by
  norm_cast at *

/-- The lead time of the `0.1c` fleet against any year that equals the launch-light arrival. -/
theorem fleet_lead_of_eq (t d y : ℝ) (hy : y = t + 2 * d) :
    fleetArrivalTime t d (1 / 10) - y = 9 * d := by
  subst hy
  apply fleet_preparation_lead

/-- The lead time is positive for every positive distance. -/
theorem nine_distance_pos (d : ℤ) (hd : 0 < d) : (0 : ℝ) < 9 * (d : ℝ) := by
  exact by positivity

/-- The repaired warning still leaves `9 * d > 0` years before the `0.1c` fleet arrives
(`src/legacy_of_stars_v3.py:1449-1462`). -/
theorem fixed_warning_lead_time (t_send d : ℤ) (hd : 0 < d) :
    fleetArrivalTime (t_send : ℝ) (d : ℝ) (1 / 10) - (launchDetectYear t_send d : ℝ)
        = 9 * (d : ℝ) ∧ (0 : ℝ) < 9 * (d : ℝ) := by
  exact ⟨fleet_lead_of_eq _ _ _ (launchDetectYear_cast t_send d), nine_distance_pos d hd⟩

/-! ## 4. Bug 2: the WOW! source may not exist when it sends the signal -/

/-- The signal received in `1977` from `1800` light-years away left its source in `177`
(`src/wow_signal_event.py:31-59`). -/
theorem wow_emission_year : observedYear 1977 1800 = 177 := by
  (
    unfold observedYear
    omega
  )

/-- Every extinct roll for the WOW! source is dead at emission: `extinct_years_ago` is drawn from
`[1800, 5000]` and the death is placed in `1977 - extinct_years_ago`
(`src/legacy_of_stars_v3.py:481, 547`). -/
theorem died_le_177_not_alive (c : CivHistory) (extinctYearsAgo : ℤ)
    (h1 : 1800 ≤ extinctYearsAgo) (h2 : extinctYearsAgo ≤ 5000)
    (hdied : c.died = 1977 - extinctYearsAgo) :
    c.died ≤ 177 ∧ ¬ c.aliveAt (observedYear 1977 1800) := by
  refine ⟨?_, ?_⟩
  · omega
  · (cases c; simp only [CivHistory.aliveAt, observedYear] at *; grind)

/-- A civilization younger than `1800` years in `1977` does not exist yet at emission
(`src/legacy_of_stars_v3.py:464-472, 542`, `origin_year = START_YEAR - civilization_age`). -/
theorem young_civ_not_alive_at_emission (c : CivHistory) (age : ℤ) (hage : age < 1800)
    (horigin : c.origin = 1977 - age) :
    ¬ c.aliveAt (observedYear 1977 1800) := by
  cases c
  simp only [CivHistory.aliveAt, observedYear] at *
  grind

/-- Probability that a living WOW! roll is younger than `1800` years. With probability `9/10` the age
is uniform on `[150, 5000]` (weight `3/4`) or on `[10, 90]` (weight `1/4`); with probability `1/10`
it is redrawn uniformly from `[1000, 100000]` (`src/legacy_of_stars_v3.py:464-472`). -/
def wowYoungProb : ℚ :=
  (9 / 10) * ((3 / 4) * ((1800 - 150) / (5000 - 150)) + (1 / 4) * 1) +
    (1 / 10) * ((1800 - 1000) / (100000 - 1000))

/-- Probability that a rolled WOW! civilization does not exist in `177`, given that the coin flip put
one there: `15/100` extinct rolls, all dead, and `85/100` living rolls, some too young. Ages are
treated as continuous, before the engine rounds the origin year. -/
def wowParadoxProb : ℚ := 15 / 100 + (85 / 100) * wowYoungProb

/-- **WOW! emission paradox.** More than half of all civilizations rolled for the WOW! source
(`src/wow_signal_event.py:31-59`, `src/legacy_of_stars_v3.py:459-549`) do not exist in the year the
signal was sent. -/
theorem wow_emission_paradox_exact_probability :
    wowParadoxProb = 5158061 / 9603000 ∧ wowParadoxProb > 1 / 2 := by
  refine ⟨?_, ?_⟩
  · ((try simp only); decide +kernel)
  · ((try simp only); decide +kernel)

/-- A roll that requires `origin ≤ 177 < died` always gives a source that exists at emission (repair
of `src/wow_signal_event.py:31-59`). -/
theorem repaired_wow_roll_alive_at_177 (c : CivHistory) (h : c.origin ≤ 177 ∧ 177 < c.died) :
    c.aliveAt (observedYear 1977 1800) := by
  (
    unfold CivHistory.aliveAt
    exact h
  )

/-- The in-game year of a generation (`src/legacy_of_stars_v3.py:1485-1491`). -/
def generationYear (g : ℤ) : ℤ := 1977 + (g - 1) * 25

/-- **Off by one.** `RESPONSE_GENERATION = 144` (`src/wow_signal_event.py:66`) is the year `5552`,
`25` years before the round trip of `3600` years ends. Generation `145` is the exact year. -/
theorem wow_gen144_off_by_one :
    generationYear 144 = 5552 ∧ generationYear 144 ≠ replyArrivalYear 1977 1800 ∧
      generationYear 145 = 5577 ∧ generationYear 145 = replyArrivalYear 1977 1800 := by
  simp [generationYear, replyArrivalYear]

/-- The year of generation `g` is the reply arrival year exactly for `g = 145`. -/
theorem wow_response_generation_iff (g : ℤ) :
    generationYear g = replyArrivalYear 1977 1800 ↔ g = 145 := by
      constructor
      · grind [generationYear, replyArrivalYear]
      · intro h
        subst h
        rfl

/-- Generation `145` is the only one whose year is the reply arrival year, and exactly one such
generation exists. -/
theorem wow_response_generation_unique :
    (∀ g : ℤ, generationYear g = replyArrivalYear 1977 1800 ↔ g = 145) ∧
      ∃! g : ℤ, generationYear g = replyArrivalYear 1977 1800 := by simp [wow_response_generation_iff]

/-! ## 5. Bug 3: radiation in flight disappears with its sender -/

/-- The engine's rule: an information attack in flight lands only if its source is still hostile in
the arrival year (`src/legacy_of_stars_v3.py:2236-2250`). The upstream comment argues that such a source
"never finished sending it"; the model below treats the emission as completed at launch. -/
def infoAttackLandsBuggy (hostileAtLaunch hostileAtArrival : Bool) : Bool :=
  hostileAtLaunch && hostileAtArrival

/-- The causal rule for a completed emission: whether it lands is fixed at launch. -/
def infoAttackLandsCausal (hostileAtLaunch _hostileAtArrival : Bool) : Bool := hostileAtLaunch

/-- The sender's state in the arrival year is not observable on Earth in that year, so it cannot
decide what arrives (`src/legacy_of_stars_v3.py:2246`). -/
theorem sender_state_at_arrival_unobservable (t_launch d : ℤ) (hd : 0 < d) :
    ¬ causallyObservableFromEarth d (t_launch + d) (t_launch + d) := by
  intro h
  have h_2 := h.right
  omega

/-- **Radiation evaporates.** Under the engine's rule the same emission lands or vanishes depending
on what happens to the sender after launch (`src/legacy_of_stars_v3.py:2236-2250`). -/
theorem buggy_info_attack_violates_radiation_invariance :
    ∃ h1 h2 h2' : Bool, infoAttackLandsBuggy h1 h2 ≠ infoAttackLandsBuggy h1 h2' := by
  simp [infoAttackLandsBuggy]

/-- The witness: a source that was hostile at launch and is not at arrival. The engine drops the
signal, the causal rule delivers it. -/
theorem buggy_info_attack_witness :
    infoAttackLandsBuggy true false = false ∧ infoAttackLandsCausal true false = true := by
  simp [infoAttackLandsBuggy, infoAttackLandsCausal]

/-- Under the causal rule nothing that happens after launch changes the outcome (repair of
`src/legacy_of_stars_v3.py:2236-2250`). -/
theorem causal_info_attack_independent_of_post_launch_fate :
    ∀ h1 h2 h2' : Bool, infoAttackLandsCausal h1 h2 = infoAttackLandsCausal h1 h2' := by
  (
    intro h1 h2 h2'
    unfold infoAttackLandsCausal
    ring
  )

/-! ## 6. Bug 4: the web dossier counts one light-travel time too many -/

/-- The gap shown by `inFlightHint`: reply arrival year minus observed year
(`web/src/messageFate.ts:81-94`, before its `max(0, _)` clamp). -/
def inFlightGapBuggy (tSend tNow d : ℤ) : ℤ := (tSend + 2 * d) - (tNow - d)

/-- The gap the text describes: receipt year minus observed year. -/
def inFlightGapFixed (tSend tNow d : ℤ) : ℤ := (tSend + d) - (tNow - d)

/-- The two gaps are the frame differences of section 1. -/
theorem inFlightGap_eq_frames (tSend tNow d : ℤ) :
    inFlightGapBuggy tSend tNow d = replyArrivalYear tSend d - observedYear tNow d ∧
      inFlightGapFixed tSend tNow d = receiptYear tSend d - observedYear tNow d := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

/-- **The dossier overcounts by `d`** in every year of the flight
(`web/src/messageFate.ts:81-94`). -/
theorem inFlightHint_overcounts_by_d (tSend tNow d : ℤ) :
    inFlightGapBuggy tSend tNow d - inFlightGapFixed tSend tNow d = d := by
  (
    unfold inFlightGapBuggy inFlightGapFixed
    omega
  )

/-- When the message is sent the dossier says `3 * d` years, but its reader is only `2 * d` years
ahead of what we see (`web/src/messageFate.ts:81-94`). -/
theorem inFlightHint_at_send_3d_ne_2d (tSend d : ℤ) (hd : 0 < d) :
    inFlightGapBuggy tSend tSend d = 3 * d ∧ inFlightGapFixed tSend tSend d = 2 * d ∧
      inFlightGapBuggy tSend tSend d ≠ inFlightGapFixed tSend tSend d := by
  refine ⟨?_, ?_⟩
  · (simp only [LegacyOfStars.LightConeCausality.inFlightGapBuggy]; first | ring1 | (field_simp; ring1) | linarith | (field_simp; linarith) | positivity)
  · refine ⟨?_, ?_⟩
    · (simp only [LegacyOfStars.LightConeCausality.inFlightGapFixed]; first | ring1 | (field_simp; ring1) | linarith | (field_simp; linarith) | positivity)
    · intro h
      grind [LegacyOfStars.LightConeCausality.inFlightGapBuggy, LegacyOfStars.LightConeCausality.inFlightGapFixed]

/-- In the year the message is read, the corrected gap is one light-travel time. -/
theorem inFlightGapFixed_at_receipt_eq_d (tSend d : ℤ) :
    inFlightGapFixed tSend (tSend + d) d = d := by
  (
    unfold inFlightGapFixed
    omega
  )

end LegacyOfStars.LightConeCausality
