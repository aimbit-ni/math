# Companion tests for `PlatonicRep`

`test_platonic_rep.py` checks the translation and repair statements numerically. It needs Python 3.9 or newer and NumPy. It uses synthetic data only, without network access, model weights or a GPU.

```bash
python3 entries/platonic-representations/verify/test_platonic_rep.py
```

The 13 tests finish in under three seconds.

| Test class | Tests | What is checked |
|---|---:|---|
| `TranslationProtocol` | 7 | Held-out rows changed to noise leave selection and fit bitwise equal, a detector for pooled statistics, whitening and Procrustes optimality, mode filter against whitened Procrustes and ridge, conditioning of pivoted-QR anchors, a reflection invisible on rank-deficient anchors |
| `RepairProtocol` | 6 | Inverted jump behind a dominant skip stream, two zero factors under gradient descent, common nullspace of an overcomplete dictionary, equal distance order with smaller CKA, full neighbor agreement with CKA near `1 / sqrt(n - 1)`, SwiGLU gauge copies and their midpoint |

The tests complement the Lean proofs and do not replace them. The measurements on pretrained models are in the [empirical report](../EMPIRICAL_VERIFICATION.md) and are not repeated here.
