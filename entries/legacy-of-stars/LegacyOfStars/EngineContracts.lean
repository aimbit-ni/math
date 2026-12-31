-- SPDX-License-Identifier: MIT
import LegacyOfStars.Basic

/-!
# Engine contracts: resources, combat and information leaks

Formal audit of `mikhashev/legacy-of-stars-2`, commit `ca8b95e0`. All line numbers refer to this
commit.

* **Swan song:** `src/legacy_of_stars_v3.py:58, 2723-2727, 3107-3158`,
  `src/swan_song_messages.py:222-229`
* **Post-biological contact:** `src/legacy_of_stars_v3.py:1277-1278, 2792-2871`,
  `src/civ_timeline.py:32-40`
* **Passive leakage:** `src/passive_leakage.py:20-40, 61-140`
* **Bounds and fleet defence:** `src/legacy_of_stars_v3.py:1744, 2069, 2276-2300`,
  `src/integration_progress.py:35`, `src/philosophical_events.py:156`

Python computes with `float`, the model exactly with `ℚ`. Random draws (`random.random()`) are not
modelled; the models return the probability before the draw instead.
-/

namespace LegacyOfStars.EngineContracts

/-! ## 1. Swan song: the gap between 20 % and 30 % knowledge -/

/-- Filter of `swan_song_targets()`, `src/legacy_of_stars_v3.py:2723-2727`, with
`SWAN_SONG_KNOWLEDGE_REQUIRED = 20` (`:58`). `isExtinct` stands for
`has_civilization and is_extinct`. -/
def inSwanSongTargets (knowledge : ℕ) (isExtinct scanned discovered : Bool) : Bool :=
  decide (20 ≤ knowledge) && isExtinct && !scanned && !discovered

/-- Feedback of `listen_for_swan_song` that the player sees. -/
inductive ScanResult
  /-- Refusal free of charge, `src/legacy_of_stars_v3.py:3120-3133`. -/
  | refused
  /-- "No data archives detected", `src/legacy_of_stars_v3.py:3136-3145`. -/
  | noArchives
  /-- "Swan song already discovered", `src/swan_song_messages.py:219-220`. -/
  | alreadyDiscovered
  /-- "Need 30%+ to detect artifacts", `src/swan_song_messages.py:223-224`. -/
  | needThirtyError
  /-- The roll takes place, `src/swan_song_messages.py:226-229`. -/
  | rolled
  deriving DecidableEq

/-- State after a scan, immediately before a possible random draw. `chance` is the probability that
this scan recovers the archive. -/
structure ScanOutcome where
  ap : ℕ
  scanned : Bool
  discovered : Bool
  result : ScanResult
  chance : ℚ

/-- Recovery probability from 30 % knowledge on, `src/swan_song_messages.py:227`. -/
def discoveryProbBuggy (k : ℚ) : ℚ := min 1 ((k - 30) / 30 * (1 / 2) + 1 / 2)

/-- Repaired recovery probability: 50 % from 20 % knowledge on, 100 % from 60 % knowledge on. -/
def discoveryProbFixed (k : ℚ) : ℚ := min 1 ((k - 20) / 40 * (1 / 2) + 1 / 2)

/-- `listen_for_swan_song` together with `discover_swan_song`,
`src/legacy_of_stars_v3.py:3107-3158` and `src/swan_song_messages.py:213-229`. -/
def listenSwanSongBuggy (ap knowledge : ℕ) (isExtinct hasSong scanned discovered : Bool) :
    ScanOutcome :=
  if knowledge < 20 ∨ isExtinct = false ∨ ap < 1 then
    ⟨ap, scanned, discovered, .refused, 0⟩
  else if hasSong = false then
    ⟨ap - 1, true, discovered, .noArchives, 0⟩
  else if discovered = true then
    ⟨ap - 1, scanned, discovered, .alreadyDiscovered, 0⟩
  else if knowledge < 30 then
    ⟨ap - 1, scanned, discovered, .needThirtyError, 0⟩
  else
    ⟨ap - 1, scanned, discovered, .rolled, discoveryProbBuggy knowledge⟩

/-- Repair: `discover_swan_song` uses the same 20 % threshold as the target list. -/
def listenSwanSongFixed (ap knowledge : ℕ) (isExtinct hasSong scanned discovered : Bool) :
    ScanOutcome :=
  if knowledge < 20 ∨ isExtinct = false ∨ ap < 1 then
    ⟨ap, scanned, discovered, .refused, 0⟩
  else if hasSong = false then
    ⟨ap - 1, true, discovered, .noArchives, 0⟩
  else if discovered = true then
    ⟨ap - 1, scanned, discovered, .alreadyDiscovered, 0⟩
  else
    ⟨ap - 1, scanned, discovered, .rolled, discoveryProbFixed knowledge⟩

/-- Action points after `n` scans of the same extinct system with an archive in the faulty code. -/
def apAfterScans (knowledge : ℕ) : ℕ → ℕ → ℕ
  | 0, ap => ap
  | n + 1, ap => apAfterScans knowledge n (listenSwanSongBuggy ap knowledge true true false false).ap

/-- The target list contains exactly the extinct and still open systems known to at least 20 %. -/
theorem inSwanSongTargets_iff (knowledge : ℕ) (isExtinct scanned discovered : Bool) :
    inSwanSongTargets knowledge isExtinct scanned discovered = true ↔
      20 ≤ knowledge ∧ isExtinct = true ∧ scanned = false ∧ discovered = false := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · cases isExtinct <;> cases scanned <;> cases discovered <;> first | (norm_num [inSwanSongTargets] at *; done) | (simp_all [inSwanSongTargets]; done)
    · refine ⟨?_, ?_⟩
      · cases isExtinct <;> cases scanned <;> cases discovered <;> first | rfl | (norm_num [inSwanSongTargets] at *; done)
      · refine ⟨?_, ?_⟩
        · cases isExtinct <;> cases scanned <;> cases discovered <;> first | rfl | (norm_num [inSwanSongTargets] at *; done)
        · cases isExtinct <;> cases scanned <;> cases discovered <;> first | rfl | (norm_num [inSwanSongTargets] at *; done)
  · simp_all [inSwanSongTargets]

/-- Complete result of a scan in the trap between 20 % and 30 % knowledge. -/
theorem listenSwanSongBuggy_trap (ap knowledge : ℕ) (hlow : 20 ≤ knowledge)
    (hhigh : knowledge < 30) (hap : 1 ≤ ap) :
    listenSwanSongBuggy ap knowledge true true false false =
      ⟨ap - 1, false, false, ScanResult.needThirtyError, 0⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hap
  simp only [Nat.add_sub_cancel_left] at *
  first | (rw [pow_add]; field_simp; done) | (simp [pow_add]; done) | (push_cast; ring) | omega
  induction k <;> simp_all [listenSwanSongBuggy]

/-- Every scan in the trap deducts 1 AP as long as one is available. -/
theorem listenSwanSongBuggy_trap_ap (ap knowledge : ℕ) (hlow : 20 ≤ knowledge)
    (hhigh : knowledge < 30) :
    (listenSwanSongBuggy ap knowledge true true false false).ap = ap - 1 := by
  grind [listenSwanSongBuggy, listenSwanSongBuggy_trap]

/-- **Main theorem.** Between 20 % and 30 % knowledge the target list offers the system, the scan
costs 1 AP, the probability of success is 0, and the system stays on the list. -/
theorem swan_song_trap_burns_ap_zero_chance (ap knowledge : ℕ) (hlow : 20 ≤ knowledge)
    (hhigh : knowledge < 30) (hap : 1 ≤ ap) :
    inSwanSongTargets knowledge true false false = true ∧
      (listenSwanSongBuggy ap knowledge true true false false).ap = ap - 1 ∧
      (listenSwanSongBuggy ap knowledge true true false false).chance = 0 ∧
      (listenSwanSongBuggy ap knowledge true true false false).discovered = false ∧
      inSwanSongTargets knowledge true
        (listenSwanSongBuggy ap knowledge true true false false).scanned
        (listenSwanSongBuggy ap knowledge true true false false).discovered = true := by
  refine ⟨?_, ?_⟩
  · ((first | rw [inSwanSongTargets_iff knowledge Bool.true Bool.false Bool.false] | rw [show inSwanSongTargets knowledge Bool.true Bool.false Bool.false = Bool.true ↔ 20 ≤ knowledge ∧ Bool.true = Bool.true ∧ Bool.false = Bool.false ∧ Bool.false = Bool.false from inSwanSongTargets_iff knowledge Bool.true Bool.false Bool.false] | simp only [inSwanSongTargets_iff knowledge Bool.true Bool.false Bool.false]); first | done | rfl | assumption | ring1 | (field_simp; ring1) | linarith | (simp [h_inst]; done) | (simp [h_inst]; ring1) | skip)
    refine ⟨?_, ?_⟩
    · first | assumption | rfl | contradiction
    · refine ⟨?_, ?_⟩
      · exact Eq.refl true
      · refine ⟨?_, ?_⟩
        · exact Eq.refl false
        · exact Eq.refl false
  · refine ⟨?_, ?_⟩
    · (have h_inst := listenSwanSongBuggy_trap ap knowledge hlow hhigh hap; simp only [h_inst])
    · refine ⟨?_, ?_⟩
      · (have h_inst := listenSwanSongBuggy_trap ap knowledge hlow hhigh hap; simp only [h_inst])
      · refine ⟨?_, ?_⟩
        · (have h_inst := listenSwanSongBuggy_trap ap knowledge hlow hhigh hap; simp only [h_inst])
        · (have h_inst := listenSwanSongBuggy_trap ap knowledge hlow hhigh hap; simp only [h_inst])
          (
            ((first | rw [inSwanSongTargets_iff knowledge Bool.true Bool.false Bool.false] | rw [show inSwanSongTargets knowledge Bool.true Bool.false Bool.false = Bool.true ↔ 20 ≤ knowledge ∧ Bool.true = Bool.true ∧ Bool.false = Bool.false ∧ Bool.false = Bool.false from inSwanSongTargets_iff knowledge Bool.true Bool.false Bool.false] | simp only [inSwanSongTargets_iff knowledge Bool.true Bool.false Bool.false]); first | done | rfl | assumption | ring1 | (field_simp; ring1) | linarith | (simp [h_inst]; done) | (simp [h_inst]; ring1) | skip)
            refine ⟨?_, ?_⟩
            · first | assumption | rfl | contradiction
            · refine ⟨?_, ?_⟩
              · exact Eq.refl true
              · refine ⟨?_, ?_⟩
                · exact Eq.refl false
                · exact Eq.refl false
          )

/-- Recursion step if the first scan costs 1 AP. -/
lemma apAfterScans_succ_of_cost (n ap knowledge : ℕ)
    (h : (listenSwanSongBuggy ap knowledge true true false false).ap = ap - 1) :
    apAfterScans knowledge (n + 1) ap = apAfterScans knowledge n (ap - 1) := by
  simp [apAfterScans, h]

/-- Recursion step of the trap: every scan deducts exactly 1 AP. -/
lemma apAfterScans_succ_trap (n ap knowledge : ℕ) (hlow : 20 ≤ knowledge)
    (hhigh : knowledge < 30) :
    apAfterScans knowledge (n + 1) ap = apAfterScans knowledge n (ap - 1) := by
  exact apAfterScans_succ_of_cost n ap knowledge (listenSwanSongBuggy_trap_ap ap knowledge hlow hhigh)

/-- Induction step of the repeated trap. -/
lemma apAfterScans_trap_step (knowledge n ap : ℕ)
    (h : apAfterScans knowledge (n + 1) ap = apAfterScans knowledge n (ap - 1))
    (ih : apAfterScans knowledge n (ap - 1) = ap - 1 - n) :
    apAfterScans knowledge (n + 1) ap = ap - (n + 1) := by exact by omega

/-- The claim that `n` scans deduct `n` AP from every AP balance. -/
def TrapDrains (knowledge n : ℕ) : Prop := ∀ ap, apAfterScans knowledge n ap = ap - n

/-- Without a scan no AP is lost. -/
lemma trapDrains_zero (knowledge : ℕ) : TrapDrains knowledge 0 := by aesop (add safe Nat.rec)

/-- The claim carries over to one more scan. -/
lemma trapDrains_succ (knowledge n : ℕ)
    (hstep : ∀ ap, apAfterScans knowledge (n + 1) ap = apAfterScans knowledge n (ap - 1))
    (ih : TrapDrains knowledge n) : TrapDrains knowledge (n + 1) := by
      (
        unfold TrapDrains
        exact fun ap => apAfterScans_trap_step knowledge n ap (hstep ap) (ih _)
      )

/-- Induction over the number of scans. -/
lemma trapDrains_induction (knowledge : ℕ) (h0 : TrapDrains knowledge 0)
    (hs : ∀ n, TrapDrains knowledge n → TrapDrains knowledge (n + 1)) :
    ∀ n, TrapDrains knowledge n := by exact Nat.rec ‹_› ‹_›

/-- The claim holds for any number of scans. -/
lemma trapDrains_all (knowledge : ℕ)
    (hstep : ∀ n ap, apAfterScans knowledge (n + 1) ap = apAfterScans knowledge n (ap - 1))
    (n : ℕ) : TrapDrains knowledge n := by exact trapDrains_induction knowledge (trapDrains_zero knowledge) (fun n1 => trapDrains_succ knowledge n1 (hstep n1)) n

/-- Version for the induction on `n` with an arbitrary AP balance. -/
lemma apAfterScans_trap_forall (knowledge : ℕ)
    (hstep : ∀ n ap, apAfterScans knowledge (n + 1) ap = apAfterScans knowledge n (ap - 1))
    (n : ℕ) : ∀ ap, apAfterScans knowledge n ap = ap - n := by apply trapDrains_all <;> assumption

/-- The trap can be repeated any number of times: `n` scans destroy `n` AP. -/
theorem swan_song_trap_repeated_drain (n ap knowledge : ℕ) (hlow : 20 ≤ knowledge)
    (hhigh : knowledge < 30) : apAfterScans knowledge n ap = ap - n := by
  exact apAfterScans_trap_forall knowledge (fun n1 ap1 => apAfterScans_succ_trap n1 ap1 knowledge hlow hhigh) n ap

/-- **Main theorem.** At 25 % knowledge the feedback reveals the hidden bit `has_swan_song`,
although the scan fails at the 30 % threshold. -/
theorem swan_song_trap_leaks_hidden_archive_bit (ap : ℕ) (hap : 1 ≤ ap) :
    (listenSwanSongBuggy ap 25 true true false false).result = ScanResult.needThirtyError ∧
      (listenSwanSongBuggy ap 25 true false false false).result = ScanResult.noArchives ∧
      (listenSwanSongBuggy ap 25 true true false false).result ≠
        (listenSwanSongBuggy ap 25 true false false false).result := by
  refine ⟨?_, ?_⟩
  · (rw [listenSwanSongBuggy_trap ap 25 (by linarith) (by linarith) hap]; done)
  · refine ⟨?_, ?_⟩
    · grind [listenSwanSongBuggy]
    · grind [listenSwanSongBuggy]

/-- The repaired curve starts with 50 % at 20 % knowledge. -/
theorem discoveryProbFixed_twenty : discoveryProbFixed 20 = 1 / 2 := by
  grind [discoveryProbFixed]

/-- At 60 % knowledge the recovery is certain, as in the previous code. -/
theorem discoveryProbFixed_sixty : discoveryProbFixed 60 = 1 := by
  grind [discoveryProbFixed]

/-- More knowledge never worsens the repaired recovery probability. -/
theorem discoveryProbFixed_mono (k₁ k₂ : ℚ) (h : k₁ ≤ k₂) :
    discoveryProbFixed k₁ ≤ discoveryProbFixed k₂ := by
  grind [LegacyOfStars.EngineContracts.discoveryProbFixed]

/-- The repaired curve is never worse than the old one. The inequality holds for every `k`, although
the old code only rolls from 30 % knowledge on. -/
theorem discoveryProbBuggy_le_fixed (k : ℚ) :
    discoveryProbBuggy k ≤ discoveryProbFixed k := by grind [LegacyOfStars.EngineContracts.discoveryProbBuggy, LegacyOfStars.EngineContracts.discoveryProbFixed]

/-- From 20 % knowledge on the repaired probability lies between 1/2 and 1. -/
theorem discoveryProbFixed_bounds (k : ℚ) (h : 20 ≤ k) :
    1 / 2 ≤ discoveryProbFixed k ∧ discoveryProbFixed k ≤ 1 := by
  refine ⟨?_, ?_⟩
  · grind [discoveryProbFixed]
  · simp_all [discoveryProbFixed]

/-- **Main theorem.** From 20 % knowledge on the repaired curve is a probability of at least 1/2, it
meets the corner values and is monotone on `[20, ∞)`. -/
theorem swan_song_patched_threshold_sound :
    (∀ k : ℚ, 20 ≤ k → 1 / 2 ≤ discoveryProbFixed k ∧ discoveryProbFixed k ≤ 1) ∧
      discoveryProbFixed 20 = 1 / 2 ∧ discoveryProbFixed 60 = 1 ∧
      (∀ k₁ k₂ : ℚ, 20 ≤ k₁ → k₁ ≤ k₂ → discoveryProbFixed k₁ ≤ discoveryProbFixed k₂) := by
  exact ⟨fun k a => ⟨(discoveryProbFixed_bounds k a).1, (discoveryProbFixed_bounds k a).2⟩, discoveryProbFixed_twenty, discoveryProbFixed_sixty, fun k₁ k₂ a => discoveryProbFixed_mono k₁ k₂⟩

/-- The repaired scan never returns the 30 % error. -/
theorem swan_song_fixed_never_needs_thirty (ap knowledge : ℕ)
    (isExtinct hasSong scanned discovered : Bool) :
    (listenSwanSongFixed ap knowledge isExtinct hasSong scanned discovered).result ≠
      ScanResult.needThirtyError := by
  grind [listenSwanSongFixed]

/-- Repaired scan of an open system with an archive: the roll always takes place. -/
lemma listenSwanSongFixed_open (ap knowledge : ℕ) (scanned : Bool) (hap : 1 ≤ ap)
    (h : 20 ≤ knowledge) :
    (listenSwanSongFixed ap knowledge true true scanned false).chance =
      discoveryProbFixed knowledge := by
  cases scanned <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.listenSwanSongFixed, LegacyOfStars.EngineContracts.discoveryProbFixed] at *; done) | (simp_all [LegacyOfStars.EngineContracts.listenSwanSongFixed, LegacyOfStars.EngineContracts.discoveryProbFixed]; done) | grind [LegacyOfStars.EngineContracts.listenSwanSongFixed, LegacyOfStars.EngineContracts.discoveryProbFixed]

/-- The 20 % threshold carries over from `ℕ` to `ℚ`. -/
lemma twenty_le_natCast (knowledge : ℕ) (h : 20 ≤ knowledge) : (20 : ℚ) ≤ (knowledge : ℚ) := by
  exact Nat.cast_le.2 h

/-- Lower bound 1/2 for integer knowledge from 20 % on. -/
lemma half_le_discoveryProbFixed_natCast (knowledge : ℕ) (h : 20 ≤ knowledge) :
    1 / 2 ≤ discoveryProbFixed (knowledge : ℚ) := by
  exact (discoveryProbFixed_bounds _ (twenty_le_natCast knowledge h)).1

/-- A lower bound carries over along an equation. -/
lemma le_of_eq_of_bound (x y c : ℚ) (h : x = y) (hc : c ≤ y) : c ≤ x := by
  exact by linarith

/-- The repaired scan of an open system succeeds with at least 50 %. -/
lemma half_le_listenSwanSongFixed_open (ap knowledge : ℕ) (scanned : Bool) (hap : 1 ≤ ap)
    (h : 20 ≤ knowledge) :
    1 / 2 ≤ (listenSwanSongFixed ap knowledge true true scanned false).chance := by
  exact le_of_eq_of_bound _ _ _ (listenSwanSongFixed_open ap knowledge scanned hap h) (half_le_discoveryProbFixed_natCast knowledge h)

/-- The same bound if the flags are given as equations. -/
lemma half_le_listenSwanSongFixed_of_flags (ap knowledge : ℕ)
    (isExtinct scanned discovered : Bool) (hap : 1 ≤ ap) (h : 20 ≤ knowledge)
    (he : isExtinct = true) (hd : discovered = false) :
    1 / 2 ≤ (listenSwanSongFixed ap knowledge isExtinct true scanned discovered).chance := by
  subst he
  subst hd
  exact half_le_listenSwanSongFixed_open ap knowledge scanned hap h

/-- Offered systems are known to at least 20 %. -/
lemma knowledge_of_target (knowledge : ℕ) (isExtinct scanned discovered : Bool)
    (h : inSwanSongTargets knowledge isExtinct scanned discovered = true) :
    20 ≤ knowledge := by
  cases isExtinct <;> cases scanned <;> cases discovered <;> first | (norm_num at *; done) | (simp_all [inSwanSongTargets]; done)

/-- Offered systems are extinct. -/
lemma extinct_of_target (knowledge : ℕ) (isExtinct scanned discovered : Bool)
    (h : inSwanSongTargets knowledge isExtinct scanned discovered = true) :
    isExtinct = true := by
  cases isExtinct <;> cases scanned <;> cases discovered <;> first | rfl | (norm_num [inSwanSongTargets] at *; done)

/-- Offered systems have not been recovered yet. -/
lemma undiscovered_of_target (knowledge : ℕ) (isExtinct scanned discovered : Bool)
    (h : inSwanSongTargets knowledge isExtinct scanned discovered = true) :
    discovered = false := by
  cases isExtinct <;> cases scanned <;> cases discovered <;> first | rfl | (norm_num [inSwanSongTargets] at *; done)

/-- After the repair every scan of a system with an archive that the target list offers has a
probability of success of at least 50 %. -/
theorem swan_song_fixed_offered_scan_has_chance (ap knowledge : ℕ)
    (isExtinct scanned discovered : Bool) (hap : 1 ≤ ap)
    (h : inSwanSongTargets knowledge isExtinct scanned discovered = true) :
    1 / 2 ≤ (listenSwanSongFixed ap knowledge isExtinct true scanned discovered).chance := by
  exact half_le_listenSwanSongFixed_of_flags ap knowledge isExtinct scanned discovered hap (knowledge_of_target knowledge isExtinct scanned discovered h) (extinct_of_target knowledge isExtinct scanned discovered h) (undiscovered_of_target knowledge isExtinct scanned discovered h)

/-! ## 2. Post-biological contact: free oracle and frozen cache -/

/-- `CivilizationStage`, `src/civ_timeline.py:32-40`. -/
inductive CivStage
  | preRadio
  | earlyRadio
  | digital
  | interplanetary
  | interstellar
  | postBio
  deriving DecidableEq

/-- Numerical value of the stage, `0` to `5`. -/
def CivStage.value : CivStage → ℕ
  | .preRadio => 0
  | .earlyRadio => 1
  | .digital => 2
  | .interplanetary => 3
  | .interstellar => 4
  | .postBio => 5

/-- The fields of a star system that `send_message` reads. `hasCiv` and `isExtinct` hold in the
observation frame of Earth, `receiptAlive` and `receiptStage` in the year the message arrives. -/
structure StarSystem where
  knowledge : ℕ
  hasCiv : Bool
  isExtinct : Bool
  /-- `system.civilization_stage`: cache from the creation roll, never updated according to
  `src/legacy_of_stars_v3.py:1277-1278`. -/
  cachedCreationStage : Option CivStage
  observedStage : CivStage
  receiptAlive : Bool
  receiptStage : CivStage

/-- Answer of `send_message` that the player sees. -/
inductive SendAck
  /-- `src/legacy_of_stars_v3.py:2792-2794`. -/
  | notEnoughAP
  /-- "follow no protocol we can address", `src/legacy_of_stars_v3.py:2803-2808`. -/
  | postBioRefusal
  /-- `_await_reply_message`, `src/legacy_of_stars_v3.py:2771-2780`. -/
  | awaitReply
  /-- "No response detected", `src/legacy_of_stars_v3.py:2867-2868`. -/
  | noResponse
  /-- "no response capability detected", `src/legacy_of_stars_v3.py:2869-2870`. -/
  | noCapability
  /-- New text of the repair without content, for systems below 20 % knowledge. -/
  | sentUnstudied
  deriving DecidableEq

/-- Result of `send_message`. The player sees `ap` and `ack`; `contacted` is the hidden fact that
somebody at the target can read and answer the message. -/
structure SendOutcome where
  ap : ℕ
  ack : SendAck
  contacted : Bool

/-- `can_answer(them)` in the arrival frame, `src/legacy_of_stars_v3.py:2849-2852`. -/
def canAnswerBuggy (s : StarSystem) : Bool :=
  s.receiptAlive && decide (1 ≤ s.receiptStage.value)

/-- Repaired arrival check: post-biological civilizations answer only with an unlocked protocol. -/
def canAnswerFixed (s : StarSystem) (canContactPostBio : Bool) : Bool :=
  canAnswerBuggy s && (decide (s.receiptStage.value < 5) || canContactPostBio)

/-- `can_answer(system.observed(send_year))`, `src/legacy_of_stars_v3.py:2865`. -/
def observedCanAnswer (s : StarSystem) : Bool :=
  s.hasCiv && !s.isExtinct && decide (1 ≤ s.observedStage.value)

/-- Message after sending, `src/legacy_of_stars_v3.py:2854-2871`. The strategy branches `2873-2974`
are merged into `awaitReply`; the open fleet alarm of the LA branch and the special treatment of
WOW! (`2840-2845`) are not part of the model. -/
def ackBuggy (s : StarSystem) : SendAck :=
  if canAnswerBuggy s = true ∨ observedCanAnswer s = true then .awaitReply
  else if s.hasCiv = true ∧ s.isExtinct = true then .noResponse
  else .noCapability

/-- Repaired message: without content below 20 % knowledge, above that only from the observation
frame. -/
def ackFixed (s : StarSystem) : SendAck :=
  if s.knowledge < 20 then .sentUnstudied
  else if observedCanAnswer s = true then .awaitReply
  else if s.hasCiv = true ∧ s.isExtinct = true then .noResponse
  else .noCapability

/-- `send_message`, `src/legacy_of_stars_v3.py:2792-2871`. The lock reads the frozen cache and comes
before every knowledge check and before the AP deduction (`2835`). -/
def sendMessageBuggy (ap : ℕ) (s : StarSystem) (canContactPostBio : Bool) : SendOutcome :=
  if ap < 1 then ⟨ap, .notEnoughAP, false⟩
  else if s.hasCiv = true ∧ s.isExtinct = false ∧ s.cachedCreationStage = some .postBio ∧
      canContactPostBio = false then ⟨ap, .postBioRefusal, false⟩
  else ⟨ap - 1, ackBuggy s, canAnswerBuggy s⟩

/-- Repair: the visible refusal requires 20 % knowledge and reads the observed stage; the protocol
lock is additionally checked in the arrival frame. -/
def sendMessageFixed (ap : ℕ) (s : StarSystem) (canContactPostBio : Bool) : SendOutcome :=
  if ap < 1 then ⟨ap, .notEnoughAP, false⟩
  else if 20 ≤ s.knowledge ∧ s.hasCiv = true ∧ s.isExtinct = false ∧
      s.observedStage = .postBio ∧ canContactPostBio = false then ⟨ap, .postBioRefusal, false⟩
  else ⟨ap - 1, ackFixed s, canAnswerFixed s canContactPostBio⟩

/-- **Main theorem.** At zero knowledge (`star.knowledge = 0` and `sterile.knowledge = 0`), sending
a message to a living post-biological system in the faulty code yields a refusal free of charge that
differs from the answer of every sterile system. -/
theorem post_bio_buggy_zero_ap_recon_oracle (ap : ℕ) (hap : 1 ≤ ap) (star sterile : StarSystem)
    (hk : star.knowledge = 0) (hciv : star.hasCiv = true) (halive : star.isExtinct = false)
    (hstage : star.cachedCreationStage = some CivStage.postBio)
    (hk' : sterile.knowledge = 0) (hciv' : sterile.hasCiv = false) :
    (sendMessageBuggy ap star false).ap = ap ∧
      (sendMessageBuggy ap star false).ack = SendAck.postBioRefusal ∧
      (sendMessageBuggy ap star false).ack ≠ (sendMessageBuggy ap sterile false).ack := by
  refine ⟨?_, ?_⟩
  · (cases star; cases sterile; simp only [sendMessageBuggy, ackBuggy, canAnswerBuggy, observedCanAnswer, CivStage.value] at *; grind)
  · refine ⟨?_, ?_⟩
    · (cases star; cases sterile; simp only [sendMessageBuggy, ackBuggy, canAnswerBuggy, observedCanAnswer, CivStage.value] at *; grind)
    · intro h
      (cases star; cases sterile; simp only [sendMessageBuggy, ackBuggy, canAnswerBuggy, observedCanAnswer, CivStage.value] at *; grind)

/-- Limit of the oracle: only hits are free. A query to a sterile system costs 1 AP, so a complete
scan of the catalogue is not free overall. -/
theorem post_bio_buggy_miss_costs_one_ap (ap : ℕ) (hap : 1 ≤ ap) (sterile : StarSystem)
    (hciv : sterile.hasCiv = false) (canContactPostBio : Bool) :
    (sendMessageBuggy ap sterile canContactPostBio).ap + 1 = ap := by
  cases sterile
  simp only [sendMessageBuggy, canAnswerBuggy, observedCanAnswer, CivStage.value] at *
  grind

/-- **Main theorem.** If the civilization was interstellar in 1977 and is post-biological on
arrival, the message bypasses the protocol lock and reaches a recipient able to answer. -/
theorem post_bio_buggy_timeline_ascension_bypass (ap : ℕ) (hap : 1 ≤ ap) (s : StarSystem)
    (hcache : s.cachedCreationStage = some CivStage.interstellar)
    (hreceipt : s.receiptStage = CivStage.postBio) (halive : s.receiptAlive = true) :
    (sendMessageBuggy ap s false).ap = ap - 1 ∧
      (sendMessageBuggy ap s false).ack = SendAck.awaitReply ∧
      (sendMessageBuggy ap s false).contacted = true := by
  refine ⟨?_, ?_⟩
  · (cases s; simp only [sendMessageBuggy, ackBuggy, canAnswerBuggy, observedCanAnswer, CivStage.value] at *; grind)
  · refine ⟨?_, ?_⟩
    · (cases s; simp only [sendMessageBuggy, ackBuggy, canAnswerBuggy, observedCanAnswer, CivStage.value] at *; grind)
    · (cases s; simp only [sendMessageBuggy, ackBuggy, canAnswerBuggy, observedCanAnswer, CivStage.value] at *; grind)

/-- The same situation after the repair: no contact without an unlocked protocol. -/
theorem post_bio_fixed_blocks_ascension_bypass (ap : ℕ) (s : StarSystem)
    (hreceipt : s.receiptStage = CivStage.postBio) :
    (sendMessageFixed ap s false).contacted = false := by
  cases s
  simp only [sendMessageFixed, ackFixed, canAnswerFixed, observedCanAnswer, CivStage.value] at *
  grind

/-- Unstudied system with a living civilization in the digital age. -/
def unstudiedLivingStar : StarSystem :=
  ⟨0, true, false, some .digital, .digital, true, .digital⟩

/-- Unstudied system without a civilization. -/
def unstudiedSterileStar : StarSystem :=
  ⟨0, false, false, none, .preRadio, false, .preRadio⟩

/-- The living example system receives "If anyone answers …" and costs 1 AP. -/
theorem sendMessageBuggy_unstudiedLivingStar :
    sendMessageBuggy 1 unstudiedLivingStar false = ⟨0, .awaitReply, true⟩ := by
  rfl

/-- The sterile example system receives "no response capability" and costs 1 AP. -/
theorem sendMessageBuggy_unstudiedSterileStar :
    sendMessageBuggy 1 unstudiedSterileStar false = ⟨0, .noCapability, false⟩ := by
  rfl

/-- The two example systems witness the remaining leak. -/
theorem unstudied_examples_distinguished :
    unstudiedLivingStar.knowledge < 20 ∧ unstudiedSterileStar.knowledge < 20 ∧
      unstudiedLivingStar.cachedCreationStage ≠ some CivStage.postBio ∧
      unstudiedSterileStar.cachedCreationStage ≠ some CivStage.postBio ∧
      (sendMessageBuggy 1 unstudiedLivingStar false).ap =
        (sendMessageBuggy 1 unstudiedSterileStar false).ap ∧
      (sendMessageBuggy 1 unstudiedLivingStar false).ack ≠
        (sendMessageBuggy 1 unstudiedSterileStar false).ack := by
  refine ⟨?_, ?_⟩
  · positivity
  · refine ⟨?_, ?_⟩
    · positivity
    · refine ⟨?_, ?_⟩
      · intro h
        contradiction
      · refine ⟨?_, ?_⟩
        · intro h
          contradiction
        · refine ⟨?_, ?_⟩
          · aesop (add safe listenSwanSongBuggy_trap)
          · intro h
            contradiction

/-- Remaining leak: even without the post-biological lock the message `2865-2870` distinguishes two
unstudied systems for 1 AP. So repairing the lock alone is not enough. -/
theorem send_ack_buggy_distinguishes_unstudied_systems :
    ∃ s t : StarSystem, s.knowledge < 20 ∧ t.knowledge < 20 ∧
      s.cachedCreationStage ≠ some CivStage.postBio ∧
      t.cachedCreationStage ≠ some CivStage.postBio ∧
      (sendMessageBuggy 1 s false).ap = (sendMessageBuggy 1 t false).ap ∧
      (sendMessageBuggy 1 s false).ack ≠ (sendMessageBuggy 1 t false).ack := by
  exact Exists.intro _ (Exists.intro _ unstudied_examples_distinguished)

/-- **Main theorem.** After the repair any two unstudied systems are indistinguishable for the
player in message and AP balance, and no recipient that is post-biological on arrival answers without an
unlocked protocol. -/
theorem post_bio_fixed_zero_knowledge_noninterference (ap : ℕ) (canContactPostBio : Bool) :
    (∀ s t : StarSystem, s.knowledge < 20 → t.knowledge < 20 →
      (sendMessageFixed ap s canContactPostBio).ap =
          (sendMessageFixed ap t canContactPostBio).ap ∧
        (sendMessageFixed ap s canContactPostBio).ack =
          (sendMessageFixed ap t canContactPostBio).ack) ∧
      (∀ s : StarSystem, s.receiptStage = CivStage.postBio →
        (sendMessageFixed ap s canContactPostBio).contacted = true →
          canContactPostBio = true) := by
  refine ⟨?_, ?_⟩
  · intro s
    intro t
    intro h
    intro h1
    refine ⟨?_, ?_⟩
    · (cases s; cases t; simp only [LegacyOfStars.EngineContracts.sendMessageFixed, LegacyOfStars.EngineContracts.ackFixed, LegacyOfStars.EngineContracts.canAnswerFixed, LegacyOfStars.EngineContracts.observedCanAnswer, LegacyOfStars.EngineContracts.canAnswerBuggy, LegacyOfStars.EngineContracts.CivStage.value, LegacyOfStars.EngineContracts.StarSystem.mk.injEq] at *; first | rfl | grind | ring | omega | (constructor <;> first | ring | omega | grind) | congr 1 <;> ring | (simp_all; done))
    · (cases s; cases t; simp only [LegacyOfStars.EngineContracts.sendMessageFixed, LegacyOfStars.EngineContracts.ackFixed, LegacyOfStars.EngineContracts.canAnswerFixed, LegacyOfStars.EngineContracts.observedCanAnswer, LegacyOfStars.EngineContracts.canAnswerBuggy, LegacyOfStars.EngineContracts.CivStage.value, LegacyOfStars.EngineContracts.StarSystem.mk.injEq] at *; first | rfl | grind | ring | omega | (constructor <;> first | ring | omega | grind) | congr 1 <;> ring | (simp_all; done))
  · intro s
    intro h
    intro h1
    (cases s; simp only [LegacyOfStars.EngineContracts.sendMessageFixed, LegacyOfStars.EngineContracts.ackFixed, LegacyOfStars.EngineContracts.canAnswerFixed, LegacyOfStars.EngineContracts.observedCanAnswer, LegacyOfStars.EngineContracts.canAnswerBuggy, LegacyOfStars.EngineContracts.CivStage.value, LegacyOfStars.EngineContracts.StarSystem.mk.injEq] at *; first | rfl | grind | ring | omega | (constructor <;> first | ring | omega | grind) | congr 1 <;> ring | (simp_all; done))

/-- The repair tightens only the post-biological rule: for all other recipients the arrival check
stays unchanged. -/
theorem canAnswerFixed_eq_buggy_of_not_postBio (s : StarSystem) (canContactPostBio : Bool)
    (h : s.receiptStage ≠ CivStage.postBio) :
    canAnswerFixed s canContactPostBio = canAnswerBuggy s := by
  cases s
  simp only [canAnswerFixed, CivStage.value] at *
  grind

/-! ## 3. Passive electromagnetic leakage -/

/-- `leakage_front`, `src/passive_leakage.py:61-71`: radius in light-years since 1935. -/
def leakageFront (year : ℚ) : ℚ := max 0 (year - 1935)

/-- `loudness`, `src/passive_leakage.py:73-86`: 1 until 2000, linear down to 2/5 until 2075. -/
def loudness (year : ℚ) : ℚ :=
  if year ≤ 2000 then 1 else if 2075 ≤ year then 2 / 5 else 1 - ((year - 2000) / 75) * (3 / 5)

/-- `get_leakage_multiplier`, `src/passive_leakage.py:109-140`. -/
def leakageMultiplier (dir silent cloak darkForest : Bool) : ℚ :=
  if darkForest then 0
  else (if dir then 7 / 10 else 1) * (if silent then 1 / 2 else 1) * (if cloak then 1 / 5 else 1)

/-- Distance factor, `src/passive_leakage.py:103-106`: `min(1, (10/d)^2)`. -/
def inverseSquareFalloff (d : ℚ) : ℚ := if d ≤ 0 then 1 else min 1 ((10 / d) ^ 2)

/-- `calculate_detection_probability`, `src/passive_leakage.py:107`, with
`BASE_DETECTION = 0.15` (`:34`). -/
def passiveDetectionProb (d year : ℚ) (dir silent cloak darkForest : Bool) : ℚ :=
  (3 / 20) * loudness year * leakageMultiplier dir silent cloak darkForest * inverseSquareFalloff d

/-- At the start of the game in 1977 the leakage reaches 42 light-years. -/
theorem leakageFront_1977 : leakageFront 1977 = 42 := by
  grind [leakageFront]

/-- The front never recedes. -/
theorem leakageFront_mono (y₁ y₂ : ℚ) (h : y₁ ≤ y₂) : leakageFront y₁ ≤ leakageFront y₂ := by
  apply sup_le_sup <;> (try assumption) <;> first | solve_by_elim (maxDepth := 3) | linarith

/-- The loudness stays between the floor 2/5 and the maximum 1. -/
theorem loudness_bounds (y : ℚ) : 2 / 5 ≤ loudness y ∧ loudness y ≤ 1 := by
  refine ⟨?_, ?_⟩
  · grind [loudness]
  · grind [loudness]

/-- Earth never gets louder over time. -/
theorem loudness_antitone (y₁ y₂ : ℚ) (h : y₁ ≤ y₂) : loudness y₂ ≤ loudness y₁ := by
  grind [loudness]

/-- Without the dark forest protocol the damping factor is at most 1. -/
lemma leakageMultiplier_off_le_one (dir silent cloak : Bool) :
    leakageMultiplier dir silent cloak false ≤ 1 := by
  cases dir <;> cases silent <;> cases cloak <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.leakageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.leakageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.leakageMultiplier]

/-- With the dark forest protocol the damping factor is at most 1. -/
lemma leakageMultiplier_dark_le_one (dir silent cloak : Bool) :
    leakageMultiplier dir silent cloak true ≤ 1 := by
  rfl

/-- A bound for both truth values holds in general. -/
lemma bool_le_one (f : Bool → ℚ) (ht : f true ≤ 1) (hf : f false ≤ 1) (b : Bool) : f b ≤ 1 := by
  cases b <;> (simp_all; done)

/-- No technology amplifies the leakage. -/
theorem leakageMultiplier_le_one (dir silent cloak darkForest : Bool) :
    leakageMultiplier dir silent cloak darkForest ≤ 1 := by
  exact bool_le_one _ (leakageMultiplier_dark_le_one dir silent cloak) (leakageMultiplier_off_le_one dir silent cloak) darkForest

/-- The damping factor is never negative. -/
lemma leakageMultiplier_nonneg (dir silent cloak darkForest : Bool) :
    0 ≤ leakageMultiplier dir silent cloak darkForest := by
  simp only [leakageMultiplier]
  positivity

/-- The damping factor lies in `[0, 1]`. -/
theorem leakageMultiplier_bounds (dir silent cloak darkForest : Bool) :
    0 ≤ leakageMultiplier dir silent cloak darkForest ∧
      leakageMultiplier dir silent cloak darkForest ≤ 1 := by
  exact ⟨leakageMultiplier_nonneg dir silent cloak darkForest, leakageMultiplier_le_one dir silent cloak darkForest⟩

/-- Complete silence occurs exactly with the dark forest protocol. -/
theorem leakageMultiplier_eq_zero_iff (dir silent cloak darkForest : Bool) :
    leakageMultiplier dir silent cloak darkForest = 0 ↔ darkForest = true := by
  constructor
  · intro h
    cases dir <;> cases silent <;> cases cloak <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.leakageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.leakageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.leakageMultiplier]
  · intro h
    subst h
    first | assumption | rfl | contradiction

/-- Without the dark forest protocol at least 7 % of the leakage remains. -/
theorem leakageMultiplier_min_nonzero (dir silent cloak darkForest : Bool)
    (h : darkForest = false) : 7 / 100 ≤ leakageMultiplier dir silent cloak darkForest := by
  subst h
  cases dir <;> cases silent <;> cases cloak <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.leakageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.leakageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.leakageMultiplier]

/-- The distance factor lies in `[0, 1]`. -/
theorem inverseSquareFalloff_bounds (d : ℚ) :
    0 ≤ inverseSquareFalloff d ∧ inverseSquareFalloff d ≤ 1 := by
  refine ⟨?_, ?_⟩
  · (
      simp only [inverseSquareFalloff] at *
      positivity
    )
  · grind [inverseSquareFalloff, zero_le_one, one_div, Nat.cast_zero, Nat.cast_one, Rat.isSquare_natCast_iff, pow_zero, Rat.cast_natCast, Real.rpow_zero, Rat.cast_zero, zero_div, Rat.le_antisymm, Rat.isSquare_intCast_iff, div_eq_mul_inv, Rat.cast_id, pow_one, Rat.add_nonneg]

/-- A factor up to 1 preserves an upper bound of nonnegative numbers. -/
lemma mul_le_cap (x c q : ℚ) (hx : 0 ≤ x) (hq : x ≤ q) (hc : c ≤ 1) : x * c ≤ q := by
  exact le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hc hx) (show x * 1 = x from by ring)) hq

/-- Two factors up to 1 do not exceed the base rate, provided the second one is nonnegative. -/
lemma base_rate_two_le (a b : ℚ) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    3 / 20 * a * b ≤ 3 / 20 := by exact le_of_le_of_eq (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by positivity)) hb) (mul_le_mul_of_nonneg_left hb' (by positivity))) (show 3 / 20 * 1 * 1 = 3 / 20 from by ring)

/-- The loudness is never negative. -/
lemma loudness_nonneg (y : ℚ) : 0 ≤ loudness y := by
  grind [loudness]

/-- The loudness is at most 1. -/
lemma loudness_le_one (y : ℚ) : loudness y ≤ 1 := by
  exact (loudness_bounds y).2

/-- The base rate times two nonnegative factors is nonnegative. -/
lemma base_rate_two_nonneg (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ 3 / 20 * a * b := by
  exact by positivity

/-- Decomposition into source strength and distance factor. -/
lemma passiveDetectionProb_eq (d year : ℚ) (dir silent cloak darkForest : Bool) :
    passiveDetectionProb d year dir silent cloak darkForest =
      3 / 20 * loudness year * leakageMultiplier dir silent cloak darkForest *
        inverseSquareFalloff d := by
  rfl

/-- Source strength: base rate times loudness times damping, without the distance factor. -/
def sourceStrength (year : ℚ) (dir silent cloak darkForest : Bool) : ℚ :=
  3 / 20 * loudness year * leakageMultiplier dir silent cloak darkForest

/-- Defining equation of the source strength. -/
lemma sourceStrength_eq (year : ℚ) (dir silent cloak darkForest : Bool) :
    sourceStrength year dir silent cloak darkForest =
      3 / 20 * loudness year * leakageMultiplier dir silent cloak darkForest := by
  (
    unfold sourceStrength loudness leakageMultiplier
    ring
  )

/-- Detection probability as source strength times distance factor. -/
lemma passiveDetectionProb_eq_source (d year : ℚ) (dir silent cloak darkForest : Bool) :
    passiveDetectionProb d year dir silent cloak darkForest =
      sourceStrength year dir silent cloak darkForest * inverseSquareFalloff d := by
  exact passiveDetectionProb_eq d year dir silent cloak darkForest

/-- Bounds for the base rate times two factors from `[0, 1]`. -/
lemma base_rate_two_bounds_of_eq (x a b : ℚ) (hx : x = 3 / 20 * a * b) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : 0 ≤ x ∧ x ≤ 3 / 20 := by
      refine ⟨?_, ?_⟩
      · subst hx
        positivity
      · subst hx
        exact le_of_le_of_eq (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by positivity)) hb) (mul_le_mul_of_nonneg_left hb' (by positivity))) (show 3 / 20 * 1 * 1 = 3 / 20 from by ring)

/-- The loudness lies in `[0, 1]`. -/
lemma loudness_unit (y : ℚ) : 0 ≤ loudness y ∧ loudness y ≤ 1 := by
  exact ⟨loudness_nonneg y, loudness_le_one y⟩

/-- Bundled version: lower bound for the base rate times two factors. -/
lemma base_rate_unit_nonneg (x a b : ℚ) (hx : x = 3 / 20 * a * b) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) : 0 ≤ x := by
  exact (base_rate_two_bounds_of_eq x a b hx ha.1 ha.2 hb.1 hb.2).1

/-- Bundled version: upper bound for the base rate times two factors. -/
lemma base_rate_unit_le (x a b : ℚ) (hx : x = 3 / 20 * a * b) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) : x ≤ 3 / 20 := by
  exact (base_rate_two_bounds_of_eq x a b hx ha.1 ha.2 hb.1 hb.2).2

/-- The source strength is never negative. -/
lemma sourceStrength_nonneg (year : ℚ) (dir silent cloak darkForest : Bool) :
    0 ≤ sourceStrength year dir silent cloak darkForest := by
  exact base_rate_unit_nonneg (sourceStrength year dir silent cloak darkForest) (loudness year) (leakageMultiplier dir silent cloak darkForest) (sourceStrength_eq year dir silent cloak darkForest) (loudness_unit year) (leakageMultiplier_bounds dir silent cloak darkForest)

/-- The source strength does not exceed the base rate. -/
lemma sourceStrength_le (year : ℚ) (dir silent cloak darkForest : Bool) :
    sourceStrength year dir silent cloak darkForest ≤ 3 / 20 := by
  exact base_rate_unit_le (sourceStrength year dir silent cloak darkForest) (loudness year) (leakageMultiplier dir silent cloak darkForest) (sourceStrength_eq year dir silent cloak darkForest) (loudness_unit year) (leakageMultiplier_bounds dir silent cloak darkForest)

/-- The source strength lies between 0 and the base rate. -/
lemma sourceStrength_bounds (year : ℚ) (dir silent cloak darkForest : Bool) :
    0 ≤ sourceStrength year dir silent cloak darkForest ∧
      sourceStrength year dir silent cloak darkForest ≤ 3 / 20 := by
  exact ⟨LegacyOfStars.EngineContracts.sourceStrength_nonneg year dir silent cloak darkForest, LegacyOfStars.EngineContracts.sourceStrength_le year dir silent cloak darkForest⟩

/-- Product of two nonnegative numbers. -/
lemma product_nonneg (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by exact by positivity

/-- A factor up to 1 keeps the base rate. -/
lemma product_le_base_rate (a b : ℚ) (ha : 0 ≤ a ∧ a ≤ 3 / 20) (hb : b ≤ 1) :
    a * b ≤ 3 / 20 := by exact mul_le_cap a b _ ha.1 ha.2 hb

/-- Upper bound of the detection probability from bounds of the factors. -/
lemma passiveDetectionProb_le_of (d year : ℚ) (dir silent cloak darkForest : Bool)
    (hs : 0 ≤ sourceStrength year dir silent cloak darkForest ∧
      sourceStrength year dir silent cloak darkForest ≤ 3 / 20)
    (hf : inverseSquareFalloff d ≤ 1) :
    passiveDetectionProb d year dir silent cloak darkForest ≤ 3 / 20 := by exact product_le_base_rate _ _ hs hf

/-- The detection probability is never negative, because the distance factor lies in `[0, 1]`. -/
lemma passiveDetectionProb_nonneg_of_falloff (d year : ℚ) (dir silent cloak darkForest : Bool) :
    0 ≤ passiveDetectionProb d year dir silent cloak darkForest := by
      (
        unfold LegacyOfStars.EngineContracts.passiveDetectionProb
        unfold LegacyOfStars.EngineContracts.loudness LegacyOfStars.EngineContracts.leakageMultiplier LegacyOfStars.EngineContracts.inverseSquareFalloff
        (
          have product_nonneg : (0 ≤ (3 / 20 * if year ≤ 2000 then 1 else if 2075 ≤ year then 2 / 5 else 1 - (year - 2000) / 75 * (3 / 5)) * if darkForest = Bool.true then 0 else ((if dir = Bool.true then 7 / 10 else 1) * if silent = Bool.true then 1 / 2 else 1) * if cloak = Bool.true then 1 / 5 else 1) → (0 ≤ if d ≤ 0 then 1 else Min.min 1 ((10 / d) ^ 2)) → 0 ≤ ((3 / 20 * if year ≤ 2000 then 1 else if 2075 ≤ year then 2 / 5 else 1 - (year - 2000) / 75 * (3 / 5)) * if darkForest = Bool.true then 0 else ((if dir = Bool.true then 7 / 10 else 1) * if silent = Bool.true then 1 / 2 else 1) * if cloak = Bool.true then 1 / 5 else 1) * if d ≤ 0 then 1 else Min.min 1 ((10 / d) ^ 2) := by
            intro h h1
            positivity
          exact product_nonneg (LegacyOfStars.EngineContracts.sourceStrength_bounds year dir silent cloak darkForest).1 (LegacyOfStars.EngineContracts.inverseSquareFalloff_bounds d).1
        )
      )

/-- The detection probability never exceeds 15 %. -/
lemma passiveDetectionProb_le (d year : ℚ) (dir silent cloak darkForest : Bool) :
    passiveDetectionProb d year dir silent cloak darkForest ≤ 3 / 20 := by
  exact passiveDetectionProb_le_of d year dir silent cloak darkForest (sourceStrength_bounds year dir silent cloak darkForest) (inverseSquareFalloff_bounds d).2

/-- The detection probability per generation lies between 0 and 15 %. -/
theorem passiveDetectionProb_bounds (d year : ℚ) (dir silent cloak darkForest : Bool) :
    0 ≤ passiveDetectionProb d year dir silent cloak darkForest ∧
      passiveDetectionProb d year dir silent cloak darkForest ≤ 3 / 20 := by
  refine ⟨?_, ?_⟩
  · exact passiveDetectionProb_nonneg_of_falloff d year dir silent cloak darkForest
  · exact passiveDetectionProb_le d year dir silent cloak darkForest

/-- Under the dark forest protocol passive detection is impossible. -/
theorem dark_forest_protocol_zero_detection (d y : ℚ) (dir silent cloak : Bool) :
    passiveDetectionProb d y dir silent cloak true = 0 := by
  cases dir <;> cases silent <;> cases cloak <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.passiveDetectionProb, LegacyOfStars.EngineContracts.loudness, LegacyOfStars.EngineContracts.leakageMultiplier, LegacyOfStars.EngineContracts.inverseSquareFalloff] at *; done) | (simp_all [LegacyOfStars.EngineContracts.passiveDetectionProb, LegacyOfStars.EngineContracts.loudness, LegacyOfStars.EngineContracts.leakageMultiplier, LegacyOfStars.EngineContracts.inverseSquareFalloff]; done) | grind [LegacyOfStars.EngineContracts.passiveDetectionProb, LegacyOfStars.EngineContracts.loudness, LegacyOfStars.EngineContracts.leakageMultiplier, LegacyOfStars.EngineContracts.inverseSquareFalloff]

/-! ## 4. State bounds and planetary defence -/

/-- `self.public_support -= 50`, `src/legacy_of_stars_v3.py:1744`, without a lower bound. Only
`end_turn` clamps the value again (`:2069`). -/
def darkForestSupportBuggy (support : ℤ) : ℤ := support - 50

/-- `min(1.0, level + amount)`, `src/integration_progress.py:35`, without a lower bound. -/
def addIntegrationBuggy (level amount : ℚ) : ℚ := min 1 (level + amount)

/-- Counterexample to `src/legacy_of_stars_v3.py:1744`: 35 % support becomes −15 %. -/
theorem dark_forest_support_underflow_bug : (35 : ℤ) - 50 = -15 ∧ (-15 : ℤ) < 0 := by
  exact ⟨by omega, by omega⟩

/-- The protocol drops below zero exactly for support below 50 %. -/
theorem dark_forest_support_negative_iff (support : ℤ) :
    darkForestSupportBuggy support < 0 ↔ support < 50 := by
  simp [darkForestSupportBuggy]

/-- The usual clamp (`src/legacy_of_stars_v3.py:2069`) keeps every value in `[0, 100]`. -/
theorem clamped_support_in_bounds (s : ℚ) :
    0 ≤ max 0 (min 100 s) ∧ max 0 (min 100 s) ≤ 100 := by
  refine ⟨?_, ?_⟩
  · rcases min_cases (100 : ℚ) s with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [le_max_left (0 : ℚ) (min 100 s)]
  · rcases max_cases (0 : ℚ) (min 100 s) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [min_le_left (100 : ℚ) s]

/-- Counterexample to `src/integration_progress.py:35`: "Biological Primacy" (−0.1,
`src/philosophical_events.py:156`) turns 5 % integration into −5 %. -/
theorem integration_negative_drift_bug :
    (1 / 20 : ℚ) + (-1 / 10) = -1 / 20 ∧ (-1 / 20 : ℚ) < 0 := by
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

/-- The faulty increment becomes negative exactly if the sum is negative. -/
theorem addIntegrationBuggy_neg_iff (level amount : ℚ) :
    addIntegrationBuggy level amount < 0 ↔ level + amount < 0 := by
  simp [LegacyOfStars.EngineContracts.addIntegrationBuggy]

/-- With a lower bound the integration stays in `[0, 1]`. -/
theorem clamped_integration_in_unit_interval (x δ : ℚ) :
    0 ≤ max 0 (min 1 (x + δ)) ∧ max 0 (min 1 (x + δ)) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rcases min_cases (1 : ℚ) (x + δ) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [le_max_left (0 : ℚ) (min 1 (x + δ))]
  · rcases max_cases (0 : ℚ) (min 1 (x + δ)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [min_le_left (1 : ℚ) (x + δ)]

/-- Damage factor, `src/legacy_of_stars_v3.py:2284-2287`. Sources of the factors: emergency defence
and evacuation `src/attack_warning.py:48-56`, orbital grid `src/legacy_of_stars_v3.py:1678`,
WOW! silence `src/wow_signal_event.py:102`, Von Neumann defence
`src/legacy_of_stars_v3.py:1761`. -/
def damageMultiplier (emerg evac orbital wowSilent vnProbe isProbe : Bool) : ℚ :=
  (if emerg then 1 / 2 else 1) * (if evac then 7 / 10 else 1) * (if orbital then 3 / 5 else 1) *
    (if wowSilent then 17 / 20 else 1) * (if vnProbe && isProbe then 7 / 10 else 1)

/-- Survival rule for devastating attacks, `src/legacy_of_stars_v3.py:2294-2300`. -/
def survivesDevastatingFleet (mult : ℚ) (backupColonies ultimateSurvival : Bool) : Bool :=
  decide (mult ≤ 1 / 2) || backupColonies || ultimateSurvival

/-- Earth is annihilated if the lead is at least 2 (`:2277-2278`) and no rescue applies. A later end
of the program through damage (`:2332`) is not modelled. -/
def earthAnnihilated (techGap : ℤ) (mult : ℚ) (backupColonies ultimateSurvival : Bool) : Bool :=
  decide (2 ≤ techGap) && !survivesDevastatingFleet mult backupColonies ultimateSurvival

/-- The damage factor splits into emergency measures with the orbital grid and passive bonuses. -/
lemma damageMultiplier_split (emerg evac orbital wowSilent vnProbe isProbe : Bool) :
    damageMultiplier emerg evac orbital wowSilent vnProbe isProbe =
      damageMultiplier emerg evac orbital false false false *
        damageMultiplier false false false wowSilent vnProbe isProbe := by
  cases emerg <;> cases evac <;> cases orbital <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.damageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.damageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.damageMultiplier]

/-- Positivity of the first partial factor. -/
lemma damageMultiplier_active_pos (emerg evac orbital : Bool) :
    0 < damageMultiplier emerg evac orbital false false false := by
  cases emerg <;> cases evac <;> cases orbital <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.damageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.damageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.damageMultiplier]

/-- The first partial factor is at most 1. -/
lemma damageMultiplier_active_le_one (emerg evac orbital : Bool) :
    damageMultiplier emerg evac orbital false false false ≤ 1 := by
  cases emerg <;> cases evac <;> cases orbital <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.damageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.damageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.damageMultiplier]

/-- Positivity of the second partial factor. -/
lemma damageMultiplier_passive_pos (wowSilent vnProbe isProbe : Bool) :
    0 < damageMultiplier false false false wowSilent vnProbe isProbe := by
  cases wowSilent <;> cases vnProbe <;> cases isProbe <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.damageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.damageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.damageMultiplier]

/-- The second partial factor is at most 1. -/
lemma damageMultiplier_passive_le_one (wowSilent vnProbe isProbe : Bool) :
    damageMultiplier false false false wowSilent vnProbe isProbe ≤ 1 := by
  cases wowSilent <;> cases vnProbe <;> cases isProbe <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.damageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.damageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.damageMultiplier]

/-- Emergency defence pushes the first partial factor to at most 1/2. -/
lemma damageMultiplier_active_emergency (evac orbital : Bool) :
    damageMultiplier true evac orbital false false false ≤ 1 / 2 := by
  cases evac <;> cases orbital <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.damageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.damageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.damageMultiplier]

/-- Orbital grid plus evacuation push the first partial factor to at most 1/2. -/
lemma damageMultiplier_active_orbital_evac (emerg : Bool) :
    damageMultiplier emerg true true false false false ≤ 1 / 2 := by
  cases emerg <;> (norm_num [damageMultiplier] at *; done)

/-- Upper bound for a product that is given as an equation. -/
lemma le_of_eq_mul_unit (x a b c : ℚ) (hx : x = a * b) (ha : 0 < a) (hac : a ≤ c)
    (hb' : b ≤ 1) : x ≤ c := by exact le_trans (le_of_le_of_eq (le_of_eq_of_le hx (mul_le_mul_of_nonneg_left hb' (by positivity))) (show a * 1 = a from by ring)) hac

/-- Positivity of a product that is given as an equation. -/
lemma pos_of_eq_mul (x a b : ℚ) (hx : x = a * b) (ha : 0 < a) (hb : 0 < b) : 0 < x := by
  exact lt_of_lt_of_eq (lt_of_eq_of_lt (show 0 = 0 * b from by ring) (mul_lt_mul_of_pos_right ha hb)) (Eq.symm hx)

/-- Bounds of the first partial factor hold for the whole damage factor. -/
lemma damageMultiplier_le_of_active (emerg evac orbital wowSilent vnProbe isProbe : Bool) (c : ℚ)
    (h : damageMultiplier emerg evac orbital false false false ≤ c) :
    damageMultiplier emerg evac orbital wowSilent vnProbe isProbe ≤ c := by exact le_of_eq_mul_unit (damageMultiplier emerg evac orbital wowSilent vnProbe isProbe) (damageMultiplier emerg evac orbital false false false) (damageMultiplier false false false wowSilent vnProbe isProbe) c (damageMultiplier_split emerg evac orbital wowSilent vnProbe isProbe) (damageMultiplier_active_pos emerg evac orbital) h (damageMultiplier_passive_le_one wowSilent vnProbe isProbe)

/-- The damage factor is positive. -/
lemma damageMultiplier_pos (emerg evac orbital wowSilent vnProbe isProbe : Bool) :
    0 < damageMultiplier emerg evac orbital wowSilent vnProbe isProbe := by
  exact pos_of_eq_mul _ _ _ (damageMultiplier_split emerg evac orbital wowSilent vnProbe isProbe) (damageMultiplier_active_pos emerg evac orbital) (damageMultiplier_passive_pos wowSilent vnProbe isProbe)

/-- No defence factor increases the damage. -/
theorem damageMultiplier_le_one (emerg evac orbital wowSilent vnProbe isProbe : Bool) :
    damageMultiplier emerg evac orbital wowSilent vnProbe isProbe ≤ 1 := by
  simp only [damageMultiplier_le_of_active, damageMultiplier_active_le_one]

/-- Emergency defence alone pushes the factor to at most 1/2. -/
theorem damageMultiplier_emergency_le (evac orbital wowSilent vnProbe isProbe : Bool) :
    damageMultiplier true evac orbital wowSilent vnProbe isProbe ≤ 1 / 2 := by
  simp only [damageMultiplier_le_of_active, damageMultiplier_active_emergency]

/-- Orbital grid plus evacuation push the factor to at most 1/2. -/
theorem damageMultiplier_orbital_evac_le (emerg wowSilent vnProbe isProbe : Bool) :
    damageMultiplier emerg true true wowSilent vnProbe isProbe ≤ 1 / 2 := by
  exact damageMultiplier_le_of_active emerg _ _ wowSilent vnProbe isProbe _ (damageMultiplier_active_orbital_evac emerg)

/-- A factor up to 1/2 satisfies the survival rule. -/
lemma survives_of_mult_le (mult : ℚ) (backupColonies ultimateSurvival : Bool)
    (h : mult ≤ 1 / 2) :
    survivesDevastatingFleet mult backupColonies ultimateSurvival = true := by
  simp_all [survivesDevastatingFleet]

/-- At or below the threshold 1/2 Earth survives every attack. -/
theorem not_annihilated_of_mult_le (techGap : ℤ) (mult : ℚ)
    (backupColonies ultimateSurvival : Bool) (h : mult ≤ 1 / 2) :
    survivesDevastatingFleet mult backupColonies ultimateSurvival = true ∧
      earthAnnihilated techGap mult backupColonies ultimateSurvival = false := by
  refine ⟨?_, ?_⟩
  · cases backupColonies <;> cases ultimateSurvival <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.survivesDevastatingFleet] at *; done) | (simp_all [LegacyOfStars.EngineContracts.survivesDevastatingFleet]; done) | grind [LegacyOfStars.EngineContracts.survivesDevastatingFleet]
  · cases backupColonies <;> cases ultimateSurvival <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.earthAnnihilated, LegacyOfStars.EngineContracts.survivesDevastatingFleet] at *; done) | (simp_all [LegacyOfStars.EngineContracts.earthAnnihilated, LegacyOfStars.EngineContracts.survivesDevastatingFleet]; done) | grind [LegacyOfStars.EngineContracts.earthAnnihilated, LegacyOfStars.EngineContracts.survivesDevastatingFleet]

/-- The damage factor is positive and never amplifies an attack. -/
theorem damageMultiplier_bounds (emerg evac orbital wowSilent vnProbe isProbe : Bool) :
    0 < damageMultiplier emerg evac orbital wowSilent vnProbe isProbe ∧
      damageMultiplier emerg evac orbital wowSilent vnProbe isProbe ≤ 1 := by
  exact ⟨damageMultiplier_pos emerg evac orbital wowSilent vnProbe isProbe, damageMultiplier_le_one emerg evac orbital wowSilent vnProbe isProbe⟩

/-- **Main theorem.** Orbital grid and WOW! silence together give 51/100. This misses the survival
threshold by exactly 1/100, and every attack with a lead of at least 2 annihilates Earth. -/
theorem orbital_plus_wow_silence_barely_annihilated :
    damageMultiplier false false true true false false = 51 / 100 ∧
      damageMultiplier false false true true false false - 1 / 2 = 1 / 100 ∧
      survivesDevastatingFleet (damageMultiplier false false true true false false)
        false false = false ∧
      ∀ techGap : ℤ, 2 ≤ techGap →
        earthAnnihilated techGap (damageMultiplier false false true true false false)
          false false = true := by
  refine ⟨?_, ?_⟩
  · grind [damageMultiplier]
  · refine ⟨?_, ?_⟩
    · grind [damageMultiplier]
    · refine ⟨?_, ?_⟩
      · grind [survivesDevastatingFleet, damageMultiplier]
      · simp_all [earthAnnihilated, damageMultiplier]
        grind [survivesDevastatingFleet]

/-- Exact factor of orbital grid plus evacuation. -/
lemma damageMultiplier_orbital_evac_eq :
    damageMultiplier false true true false false false = 21 / 50 := by
  · grind [damageMultiplier]

/-- Exact factor of emergency defence alone. -/
lemma damageMultiplier_emergency_eq :
    damageMultiplier true false false false false false = 1 / 2 := by
  simp_all [damageMultiplier]

/-- Orbital grid plus evacuation save Earth for every lead. -/
lemma orbital_evac_saves (techGap : ℤ)
    (emerg wowSilent vnProbe isProbe backupColonies ultimateSurvival : Bool) :
    survivesDevastatingFleet (damageMultiplier emerg true true wowSilent vnProbe isProbe)
        backupColonies ultimateSurvival = true ∧
      earthAnnihilated techGap (damageMultiplier emerg true true wowSilent vnProbe isProbe)
        backupColonies ultimateSurvival = false := by
  refine ⟨?_, ?_⟩
  · exact survives_of_mult_le (damageMultiplier emerg true true wowSilent vnProbe isProbe) backupColonies ultimateSurvival (damageMultiplier_le_of_active emerg true true wowSilent vnProbe isProbe (1 / 2) (damageMultiplier_active_orbital_evac emerg))
  · simp only [not_annihilated_of_mult_le, damageMultiplier_orbital_evac_le]

/-- Emergency defence saves Earth for every lead. -/
lemma emergency_saves (techGap : ℤ)
    (evac orbital wowSilent vnProbe isProbe backupColonies ultimateSurvival : Bool) :
    survivesDevastatingFleet (damageMultiplier true evac orbital wowSilent vnProbe isProbe)
        backupColonies ultimateSurvival = true ∧
      earthAnnihilated techGap (damageMultiplier true evac orbital wowSilent vnProbe isProbe)
        backupColonies ultimateSurvival = false := by
  refine ⟨?_, ?_⟩
  · exact survives_of_mult_le (damageMultiplier true evac orbital wowSilent vnProbe isProbe) backupColonies ultimateSurvival (damageMultiplier_le_of_active true evac orbital wowSilent vnProbe isProbe (1 / 2) (damageMultiplier_active_emergency evac orbital))
  · simp only [not_annihilated_of_mult_le, damageMultiplier_emergency_le]

/-- **Main theorem.** Orbital grid plus evacuation, or emergency defence alone, prevent annihilation
for every lead and regardless of all other measures. -/
theorem orbital_plus_evac_or_emergency_saves_earth
    (wowSilent vnProbe isProbe backupColonies ultimateSurvival : Bool) (techGap : ℤ) :
    damageMultiplier false true true false false false = 21 / 50 ∧
      damageMultiplier true false false false false false = 1 / 2 ∧
      (∀ emerg : Bool, survivesDevastatingFleet
        (damageMultiplier emerg true true wowSilent vnProbe isProbe)
        backupColonies ultimateSurvival = true ∧
        earthAnnihilated techGap (damageMultiplier emerg true true wowSilent vnProbe isProbe)
          backupColonies ultimateSurvival = false) ∧
      (∀ evac orbital : Bool, survivesDevastatingFleet
        (damageMultiplier true evac orbital wowSilent vnProbe isProbe)
        backupColonies ultimateSurvival = true ∧
        earthAnnihilated techGap (damageMultiplier true evac orbital wowSilent vnProbe isProbe)
          backupColonies ultimateSurvival = false) := by
  refine ⟨?_, ?_⟩
  · exact damageMultiplier_orbital_evac_eq
  · refine ⟨?_, ?_⟩
    · exact damageMultiplier_emergency_eq
    · refine ⟨?_, ?_⟩
      · intro emerg
        refine ⟨?_, ?_⟩
        · exact survives_of_mult_le (damageMultiplier emerg true true wowSilent vnProbe isProbe) backupColonies ultimateSurvival (damageMultiplier_le_of_active emerg true true wowSilent vnProbe isProbe (1 / 2) (damageMultiplier_active_orbital_evac emerg))
        · simp only [orbital_evac_saves]
      · intro evac
        intro orbital
        refine ⟨?_, ?_⟩
        · exact survives_of_mult_le (damageMultiplier true evac orbital wowSilent vnProbe isProbe) backupColonies ultimateSurvival (damageMultiplier_le_of_active true evac orbital wowSilent vnProbe isProbe (1 / 2) (damageMultiplier_active_emergency evac orbital))
        · simp only [emergency_saves]

/-- Complete characterization against fleets: without colonies and emergency infrastructure Earth
survives exactly with emergency defence or with orbital grid plus evacuation. -/
theorem fleet_survival_iff (emerg evac orbital wowSilent vnProbe : Bool) :
    survivesDevastatingFleet (damageMultiplier emerg evac orbital wowSilent vnProbe false)
      false false = true ↔ emerg = true ∨ (evac = true ∧ orbital = true) := by
  constructor
  · intro h
    cases emerg <;> cases evac <;> cases orbital <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.survivesDevastatingFleet, LegacyOfStars.EngineContracts.damageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.survivesDevastatingFleet, LegacyOfStars.EngineContracts.damageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.survivesDevastatingFleet, LegacyOfStars.EngineContracts.damageMultiplier]
  · intro h
    cases emerg <;> cases evac <;> cases orbital <;> first | rfl | decide | (norm_num [LegacyOfStars.EngineContracts.survivesDevastatingFleet, LegacyOfStars.EngineContracts.damageMultiplier] at *; done) | (simp_all [LegacyOfStars.EngineContracts.survivesDevastatingFleet, LegacyOfStars.EngineContracts.damageMultiplier]; done) | grind [LegacyOfStars.EngineContracts.survivesDevastatingFleet, LegacyOfStars.EngineContracts.damageMultiplier]

end LegacyOfStars.EngineContracts
