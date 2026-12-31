# Companion tests for `PlatonicRep`

`test_platonic_rep.py` checks the translation and repair statements numerically. It needs Python 3.9 or newer and NumPy. It uses synthetic data only, without network access, model weights or a GPU.

```bash
python3 entries/platonic-representations/verify/test_platonic_rep.py
```

The 15 tests finish in under three seconds.

| Test class | Tests | What is checked |
|---|---:|---|
| `TranslationProtocol` | 9 | Held-out rows changed to noise leave selection and fit bitwise equal, a detector for pooled statistics, whitening and Procrustes optimality, mode filter against whitened Procrustes and ridge, constant and tied predictions in both retrieval directions, degenerate inputs of CKA, mode gain and whitening, conditioning of pivoted-QR anchors, a reflection invisible on rank-deficient anchors |
| `RepairProtocol` | 6 | Inverted jump behind a dominant skip stream, two zero factors under gradient descent, common nullspace of an overcomplete dictionary, equal distance order with smaller CKA, full neighbor agreement with CKA near `1 / sqrt(n - 1)`, SwiGLU gauge copies and their midpoint |

Conventions at the boundaries:

- **Retrieval.** MRR is averaged over both directions unless one is requested. Ties count against the predictor, so a translator that maps all `N` inputs to the anchor mean scores `1 / N`. Rows equal to the anchor mean have similarity 0.
- **CKA.** The value is 0 for at most one sample and for a zero or constant Gram matrix, as in `cka_eq_zero_of_center_left` and `centerMatrix_eq_zero_of_le_one`.
- **Mode gain.** For `rho > 0` it is the Lean `modeGain`. Modes with `rho <= 0` are inactive and get gain 0, whereas the Lean formula reads 1 at `rho = p = 0`.
- **Whitening.** Without shrinkage, directions without variance get gain 0, and whitening is undone with the pseudoinverse.
- **Invalid input.** NaN and infinite values raise `ValueError`, and so do negative shrinkage and mismatched shapes.

The tests complement the Lean proofs and do not replace them. The measurements on pretrained models are in the [empirical report](../EMPIRICAL_VERIFICATION.md) and are not repeated here. Their code and saved results are in [`benchmarks/`](../benchmarks/README.md).
