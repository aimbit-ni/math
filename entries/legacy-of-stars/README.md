# Relativistic Light Cones, Absorbing Dark-Forest Dynamics, and Engine Contracts in Legacy of Stars (`LegacyOfStars`)

A formal specification audit and mathematical analysis of **[mikhashev/legacy-of-stars-2](https://github.com/mikhashev/legacy-of-stars-2/tree/ca8b95e071474f017e67959f6aa3e09b6625dbfe)** at commit `ca8b95e071474f017e67959f6aa3e09b6625dbfe` (v1.0). The library contains **573 verified proofs** across six domain modules in Lean 4 and Mathlib `v4.33.1`. All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `admit`, `native_decide`, or `bv_decide`.

The simulation couples a 94-star Gaia DR3 catalog, four relativistic time frames (`observed`, `present`, `receipt`, `reply`), a five-strategy Dark Forest evolutionary drift chain, dual-DNA Great Filter mortality, and `0.12c` interstellar ark seeding. The formalization establishes exact rational catalog priors, an existence dichotomy for spacefaring extraterrestrial intelligence under ark seeding, asymptotic absorption of the strategy Markov chain into deceptive predators (`LBA`), sharp light-cone contact windows, and calibration queue bounds, while isolating concrete causality, information-leak, and state-contract counterexamples paired with verified repairs. The [witness report](FINDINGS_AND_WITNESSES.md) maps each formal model and counterexample to pinned upstream lines and states every modeling restriction.

The [upstream repository](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/LICENSE) is licensed under the MIT License. All Lean specifications, proofs, documentation, and [standalone Python companion tests](verify/) in this entry are original work released under the [MIT License](LICENSE).

## Module Overview

| Module | Proofs | Scope |
|---|---:|---|
| [`LegacyOfStars/Basic.lean`](LegacyOfStars/Basic.lean) | 0 | Shared targeted Mathlib imports |
| [`LegacyOfStars/GalacticPrior.lean`](LegacyOfStars/GalacticPrior.lean) | **117** | Spectral habitability branch order, exact 94-star Gaia DR3 strata probabilities, log-distance prior, Copernican limit |
| [`LegacyOfStars/LightConeCausality.lean`](LegacyOfStars/LightConeCausality.lean) | **53** | Relativistic time frames, phantom windows, $L > 2d$ dialogue threshold, four causality counterexamples and repairs |
| [`LegacyOfStars/DarkForestMarkov.lean`](LegacyOfStars/DarkForestMarkov.lean) | **98** | Dark Forest payoffs, Zaitsev silent equilibrium, Generation-1 METI risk ceiling, absorbing `LBA` Markov chain and reversible fix |
| [`LegacyOfStars/GenesisAndGreatFilter.lean`](LegacyOfStars/GenesisAndGreatFilter.lean) | **141** | Dual-DNA 40-generation Great Filter survival dichotomy, `0.12c` Genesis ark maturation, ETI existence dichotomy |
| [`LegacyOfStars/CalibrationNoGo.lean`](LegacyOfStars/CalibrationNoGo.lean) | **58** | Deep-sky (`60–160` LY) FIFO discovery starvation, shell-split repair, exact T5 stage-crossing measures |
| [`LegacyOfStars/EngineContracts.lean`](LegacyOfStars/EngineContracts.lean) | **106** | Swan-song `20%..29%` AP/oracle trap, post-biological recon leaks and ascension bypass, `1/d^2` leakage, fleet survival algebra |
| **Total** | **573** | **573 public source proofs and 0 private helpers** |

[`Axioms.lean`](Axioms.lean) contains one `#print axioms` check for all 574 exported theorem constants across `LegacyOfStars` (573 source theorems/lemmas plus the structure proof projection `CivHistory.hpos`). The [environment audit](../../scripts/verify_all.sh) inspects all compiled `TheoremVal` and `DefinitionVal` constants in the kernel environment.

## Key Mathematical & Systems Findings

### Exact Gaia DR3 catalog priors and the ark-seeding existence dichotomy

In [`src/legacy_of_stars_v3.py:194–211`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/legacy_of_stars_v3.py#L194-L211) and [`lines 231–247`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/legacy_of_stars_v3.py#L231-L247), the `O`/`B` spectral rejection precedes the `IV` subgiant test (scoring Regulus `B8IV` at weight `0`, while Procyon `F5IV-V` receives main-sequence weight `3/5`), and `distance_prior(d)` equals `1` identically on all 85 catalog stars within $d \le 60$ light-years (`GalacticPrior.distancePrior_near_eq_one`). Exact rational evaluation at `BASE_CIV_CHANCE = 8/25` and `EXTINCT_AT_CREATION_CHANCE = 3/20` yields expected count $2284/125 = 18.272$, an empty-sky probability below $10^{-9}$ (`GalacticPrior.stratum60LY_eti_exceeds_nine_nines`), and at least one living civilization in 1977 with probability exceeding $1 - 10^{-7}$ (`GalacticPrior.stratum60LY_living_eti_1977_exceeds_seven_nines`). Free of game constants, any positive per-star probability $\varepsilon \in (0, 1]$ satisfies $1 - e^{-\varepsilon M} \le 1 - (1 - \varepsilon)^M \to 1$ (`GalacticPrior.cosmicETIProb_exp_lower_bound`, `GalacticPrior.cosmic_eti_tendsto_one_for_any_positive_rate`).

Even when every catalog star is initially sterile, exogenous hostile attacks equal zero (`GenesisAndGreatFilter.empty_galaxy_zero_exogenous_attacks`) and every habitable star satisfies the sterility check of [`src/genesis_project.py:111–119`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/genesis_project.py#L111-L119). By excluded middle, `GenesisAndGreatFilter.final_boss_eti_existence_dichotomy` and `GenesisAndGreatFilter.final_boss_proxima` prove that either an exogenous civilization already exists, or any surviving Earth program that launches a `0.12c` (`3` LY/generation) Genesis ark when attack count is zero produces a stage-4 spacefaring civilization within $\lceil d/3 \rceil + 40$ generations (`42` generations, or `1,050` years, for Proxima Centauri at $4.24$ LY). Over the 40-generation maturation window after the 30-generation grace period, integrated survival (`0.07%`/gen) exceeds $97.2$% whereas unintegrated crisis mortality (`9.6%`/gen) leaves survival below $2$% (`GenesisAndGreatFilter.great_filter_40gen_survival_dichotomy`).

### Absorbing `LBA` predator drift in the strategy Markov chain

In [`src/civ_timeline.py:115–126`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/civ_timeline.py#L115-L126) and [`lines 358–371`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/civ_timeline.py#L358-L371), ordinary drift ($3/200$ per century) moves along `L <-> LR <-> LB` and rare drift ($1/400$ in the `elif` branch) maps `LR -> LA`, `LA -> LR`, and `LB -> LBA`, while `LBA` (*Listen, Broadcast & Annihilate*) has neither ordinary neighbors nor a rare outgoing transition. Conditional on survival, the Dirac mass $\delta_{\mathrm{LBA}}$ is the unique stationary distribution (`DarkForestMarkov.unique_stationary_distribution_is_lba`), every three centuries contract non-`LBA` mass by at least $1 - 591 / 12\,800\,000\,000$ (`DarkForestMarkov.step3_lba_gain`), and every initial strategy mixture converges to $100$% `LBA` as centuries tend to infinity (`DarkForestMarkov.markov_converges_to_total_dark_forest`). Adding the symmetric rare exit `"LBA": "LB"` ($1/400$) restores a positive stationary distribution `(200, 400, 200, 394, 197) / 1391` in which peaceful strategies `L + LR + LB` retain a permanent $800 / 1391 \approx 57.51$% majority (`DarkForestMarkov.reversible_peaceful_majority`).

### Relativistic causality violations and information-leak counterexamples

In the engine's `CivState.alive` model (where end of radio emission coincides with extinction), a civilization of lifetime $L \le d$ is never simultaneously visible and alive (`LightConeCausality.short_lived_always_dead_on_first_sight`), and two-way reactive contact after observing its light requires $L > 2d$ (`LightConeCausality.reactive_dialogue_requires_lifetime_gt_two_d`). Auditing the pinned source against these light-cone and visibility invariants identifies four causality violations and four contract defects:

1. **Superluminal fleet warnings and `LBA` bait-trap self-exposure** ([`src/legacy_of_stars_v3.py:2886–2935`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/legacy_of_stars_v3.py#L2886-L2935)): `_schedule_attack` appends to `pending_attack_warnings` and increments `dark_forest_evidence` in the send turn $t_{\mathrm{send}}$ — $2d$ years before launch light can reach Earth (`LightConeCausality.retaliatory_launch_unobservable_at_send`), distinguishing high-deception `LBA` traps from honest `LB` broadcasters immediately upon transmission (`LightConeCausality.buggy_threat_count_exposes_trap`). Deferring detection to $t_{\mathrm{send}} + 2d$ hides the trap until causal arrival while leaving $9d > 0$ years before a $0.10c$ strike (`LightConeCausality.fixed_threat_count_hides_trap`, `LightConeCausality.fixed_warning_lead_time`).
2. **WOW! `177 AD` emission paradox and Generation-144 offset** ([`src/wow_signal_event.py:31–66`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/wow_signal_event.py#L31-L66)): anchoring `_roll_civilization` at `1977` for a signal emitted at $d = 1800$ LY (`177 AD`) yields exact fraction $5\,158\,061 / 9\,603\,000 \approx 53.713$% of inhabited rolls not alive in `177 AD` (`LightConeCausality.wow_emission_paradox_exact_probability`), while `RESPONSE_GENERATION = 144` lands at year `5552` (`3575` yr) rather than `5577` (`Gen 145`, `LightConeCausality.wow_gen144_off_by_one`).
3. **Mid-flight radiation cancellation, instantaneous Genesis greetings, and `3d` dossier overcount**: `_deliver_pending_info_attacks` ([`src/legacy_of_stars_v3.py:2236–2250`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/legacy_of_stars_v3.py#L2236-L2250)) discards electromagnetic signals in flight if the sender dies after emission (`LightConeCausality.buggy_info_attack_violates_radiation_invariance`); allied Genesis colonies ([`src/genesis_project.py:216–226`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/genesis_project.py#L216-L226)) deliver greetings with `0`-generation delay across $d > 0$ LY (`GenesisAndGreatFilter.genesis_allied_greeting_instantaneous_ftl`); and [`web/src/messageFate.ts:81–94`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/web/src/messageFate.ts#L81-L94) reports $(t_{\mathrm{send}} + 2d) - (t_{\mathrm{now}} - d) = 3d$ at send instead of $2d$ (`LightConeCausality.inFlightHint_at_send_3d_ne_2d`).
4. **Swan-song `20%..29%` AP/oracle trap, post-biological leaks, FIFO `60–160` LY starvation, and `51/100` defense margin**: [`src/legacy_of_stars_v3.py:58, 3114–3136`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/legacy_of_stars_v3.py#L3114-L3136) vs [`src/swan_song_messages.py:225`](https://github.com/mikhashev/legacy-of-stars-2/blob/ca8b95e071474f017e67959f6aa3e09b6625dbfe/src/swan_song_messages.py#L225) deducts `1 AP` at $0$% discovery chance for $20 \le \text{knowledge} < 30$ while leaking `has_swan_song` (`EngineContracts.swan_song_trap_burns_ap_zero_chance`, `EngineContracts.swan_song_trap_leaks_hidden_archive_bit`); unstudied `POST_BIOLOGICAL` stars return a `0-AP` refusal oracle while timeline ascensions bypass the cached creation-stage check (`EngineContracts.post_bio_buggy_zero_ap_recon_oracle`, `EngineContracts.post_bio_buggy_timeline_ascension_bypass`); FIFO catalog discovery caps expected known stars by Generation 60 at $3209 / 40 = 80.225 < 86$, starving the `60–160` LY band (`CalibrationNoGo.fifo_deep_sky_starvation_gen60`); and `Orbital Defense Grid` ($3/5$) plus `Silent Wisdom` ($17/20$) yields $51 / 100 > 1 / 2$, missing `DEVASTATING` fleet survival by $1 / 100$ (`EngineContracts.orbital_plus_wow_silence_barely_annihilated`, `EngineContracts.fleet_survival_iff`).

## Verification

Run from the collection root with the pinned Lean toolchain (`v4.33.1`) and Python 3.9 or later:

```bash
lake exe cache get
lake build LegacyOfStars
bash scripts/verify_all.sh entries/legacy-of-stars
python3 entries/legacy-of-stars/verify/test_legacy_of_stars.py
```

The [companion test guide](verify/README.md) documents the 14 offline `unittest` checks. No upstream checkout, external Python packages, or network access are required.

## Open Directions

- Decouple the strategy drift operator `stepDist` from the survival conditioning by modeling the joint absorbing Markov chain with century-by-century extinction hazards across technological stages (`src/civ_timeline.py:340–357`), deriving closed-form expected `LBA` encounter shares at finite horizons ($T = 50$ centuries).
- Replace the expectation bound `expectedKnown bonus 59 ≤ 3209 / 40` in `CalibrationNoGo.lean` with exact binomial/Poisson-binomial tail bounds $P(K_{59} \ge 86)$ across all feasible technology research schedules.
- Separate physical civilization survival $[t_0, t_{\mathrm{died}})$, omnidirectional radio leakage $[t_0, t_{\mathrm{leak}})$ under inverse-square sensitivity horizons, and directed reception $[t_0, t_{\mathrm{rx}})$ in `LightConeCausality.lean` to model radio-quiet post-digital civilizations independently of extinction.

## Citation

```bibtex
@misc{ioannidis2026legacyofstars,
  author       = {Ioannidis, Nikolaos},
  title        = {Relativistic Light Cones, Absorbing Dark-Forest Dynamics, and Engine Contracts in {Legacy of Stars}},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/legacy-of-stars}}
}
```
