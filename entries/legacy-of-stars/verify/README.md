# Companion Tests for `LegacyOfStars`

`test_legacy_of_stars.py` verifies the exact rational catalog invariants, Markov-chain absorption and reversible stationary weights, relativistic light-cone boundaries, calibration queue bounds, and state-machine counterexamples formalized in `LegacyOfStars`. It requires only Python 3.9 or newer (`fractions`, `math`, `unittest` from the standard library) and runs offline without an upstream checkout, external packages, or network access.

```bash
python3 entries/legacy-of-stars/verify/test_legacy_of_stars.py
```

| Test class | Checks |
|---|---|
| `GalacticPriorTests` | Exact rational strata weights and civilization probabilities across `<= 10`, `<= 20`, and `<= 60` LY (`P(exists ETI) > 1 - 10^-9`, `P(living in 1977) > 1 - 10^-7`), `B8IV` vs `F5IV-V` branch ordering, and monotone log-distance prior bounds |
| `LightConeAndWowTests` | Phantom window `[max(origin + d, died), died + d)`, `L <= d` and `L > 2d` contact thresholds, tachyonic `2d` fleet-detection lead, exact `5158061 / 9603000` WOW! `177 AD` non-existence measure, `Gen 144` (`5552`) vs `Gen 145` (`5577`), mid-flight signal cancellation, and `3d` vs `2d` dossier arithmetic |
| `DarkForestMarkovTests` | Zaitsev `{L, LR}` silent equilibrium, Generation-1 METI signal-to-risk ratio `25 / 8 < 5`, unique absorbing `LBA` stationary point, 3-step escape floor `591 / 12800000000`, and reversible stationary law `(200, 400, 200, 394, 197) / 1391` (`800 / 1391` peaceful majority) |
| `GenesisAndCalibrationTests` | `0.12c` (`3` LY/gen) Proxima `42`-generation maturation, `(1 - 7/10000)^40 > 97.2%` vs `(1 - 12/125)^40 < 2%` Great Filter survival dichotomy, causal allied greeting delay, FIFO Generation-60 expectation bound `3209 / 40 < 86` (`3147 / 40` with early-tier caps), and T5 stage-crossing measures `33161 / 96030` and `105983 / 153648` |
| `EngineContractTests` | `20%..29%` Swan Song AP drain and archive-bit oracle vs repaired `[20, 60]` probability ramp, `0-AP` post-biological unstudied recon leak and cached timeline-ascension bypass, `1 / d^2` passive leakage bounds, unclamped support/integration counterexamples, and `51 / 100` vs `21 / 50` planetary defense survival lattice |
