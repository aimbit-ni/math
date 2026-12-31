# Empirical verification on pretrained models

> **Scope.** The theorems in `PlatonicRep.*` are proved in Lean for the exact models and hypotheses they state. Everything in this report is a measurement on particular checkpoints: `DINOv2-base`, `Qwen3.5-0.8B`, `Qwen3-0.6B-diffusion-bd3lm-v0.1`, `SmolLM2-135M` and `SmolLM2-360M`. Real models satisfy the hypotheses of the theorems only approximately. The theorems motivate the methods and explain failure modes; they do not certify any number below, and no number below supports a theorem.

Both campaigns ran on 31 December 2026 on one Apple M1 Max under macOS 27.2 with Python 3.13.11. The machine was shared with other jobs, so timings are upper estimates. Brackets give 95 % bootstrap intervals over test items. They do not cover retraining, the choice of split or other checkpoints. MRR is the mean reciprocal rank, averaged over both retrieval directions. Ties count against the translator.

| Question | Measured answer |
|---|---|
| Does vision translate linearly into language space on unseen topics? | Weakly: MRR 0.097 with ridge against 0.017 by chance |
| Does whitened Procrustes beat ridge? | No: 0.071 against 0.097, better in 0 of 10 splits |
| Does a mode filter repair it? | Yes against whitening (+0.030), not shown against ridge (+0.003, interval contains 0) |
| Does an independent donor repair a removed MLP projection? | Yes, by 98.6 % of the KL at layer 11; at three of five sites the model's own input does better |
| Do routed specialists keep their gains? | Yes on their own domains (96.7 % and 99.1 %), not on executable code (7 of 22 against 16 of 22) |

# Part I: alignment and translation across modalities and paradigms

**Data.** 1,023 image and caption pairs of `wit_1024` (one duplicate caption removed) with five topic labels, 400 GSM8K problems and 400 ARC questions. Topics were labeled from the captions before any alignment result was known. Means, spectra, rotations, layers and hyperparameters come from anchor rows only. A separate test replaced held-out rows by noise and obtained the same configuration and weights.

## Null-calibrated alignment

The null distribution uses 200 permutations and calibrates the maximum over all layer pairs, following [Gröger, Wen and Brbić (arXiv:2602.14486)](https://arxiv.org/abs/2602.14486). `mKNN` uses ten neighbors. This table was computed on all 1,024 pairs, including the duplicate caption.

| Metric | Best DINOv2 layer | Best Qwen3.5 layer | Raw | Null mean | 95 % threshold | Calibrated | p |
|---|---|---:|---:|---:|---:|---:|---:|
| CKA | patch, 12 | 18 | 0.325 | 0.087 | 0.089 | 0.258 | 0.005 |
| mKNN | patch, 12 | 18 | 0.093 | 0.012 | 0.013 | 0.081 | 0.005 |

Both metrics select the same pair and exceed all 200 permutations, so `p = 1/201` is the smallest value this test can return. The two scores have different scales and should not be compared with each other. `ViewTopology.ordinal_alignment_without_isometry` shows that equal neighborhoods do not imply equal kernels.

## DINOv2 to Qwen3.5 on unseen topics

Each of the ten splits holds out two of five topics. "Wins" counts the splits in which the mode filter has the higher MRR.

| Translator | MRR | Filtered minus this | Wins |
|---|---:|---:|---:|
| Ridge | 0.097 [0.089, 0.107] | +0.003 [-0.001, +0.007] | 6/10 |
| Procrustes, unwhitened | 0.080 [0.073, 0.089] | +0.020 [+0.015, +0.026] | 10/10 |
| Whitened Procrustes (v2.0) | 0.071 [0.064, 0.078] | +0.030 [+0.024, +0.036] | 9/10 |
| Mode-filtered (v2.1) | 0.101 [0.092, 0.111] | | |
| Random orthogonal map | 0.017 | | |

The filter multiplies a mode with canonical correlation $\rho$ by $\max(1 - \tau/\rho, 0)\, \rho^p$. At $p = 0$, $\tau = 0$ every mode has gain 1, which is whitened Procrustes. At $p = 1$, $\tau = 0$ the gain is $\rho$, which is ridge on the retained subspaces (`ProtocolAndSuperposition.modeGain_whitened_vs_ridge_duality`). A positive floor removes all modes with $\rho \le \tau$ (`modeGain_hard_threshold_zero`). Seen-topic cross-validation chose the ridge setting in 3 of 10 splits. The filter searched 1,200 settings, ridge 7.

`AdapterTransfer.procrustes_optimal` states optimality among orthogonal maps for the fitted anchor loss. It makes no claim about unseen topics, and here whitening gave noisy modes unit gain.

## Retrieval and classification favor different gains

A linear classifier was trained on captions only and applied to translated photographs. The heads are a linear probe and cosine prototypes. Sinkhorn balancing is transductive: it uses the unlabeled test batch and assumes balanced classes.

| Translator | Unseen classes, five allowed: linear | Unseen classes, five allowed: prototypes | Balanced 5-way: linear | Balanced 5-way: prototypes | Balanced 5-way: Sinkhorn |
|---|---:|---:|---:|---:|---:|
| Ridge | 0.0 % | 21.2 % | 48.3 % | 57.5 % | 70.3 % |
| Procrustes, unwhitened | 2.1 % | 44.0 % | 52.5 % | 64.8 % | 69.4 % |
| Whitened (`p = 0`) | 11.0 % | 54.4 % | 55.5 % | 68.1 % | 70.0 % |
| Mode-filtered | 0.0 % | 17.7 % | 44.9 % | 56.4 % | 68.8 % |

- The first two columns use photographs of unseen classes only. The other columns use a mixed test with equal class weights, chance 20 %. A probe trained on labeled photographs reaches 83.3 %.
- With a linear head, ridge and the filter never name an unseen class. Whitening with prototypes reaches 54.4 %, starting from 11.0 % with the linear head.
- Damping modes helps retrieval but pulls translations towards the anchor mean. Unit gain keeps their scale and is better for classifying single images.
- Whitening with prototypes, 68.1 % [65.4, 70.7], is the best single-image cell of a table with 20 cells and was selected after the results were known. The variant fixed in advance (filter, balanced and rescaled head) reached 53.5 % [51.7, 55.1] and recognized unseen classes in 1.3 % of cases.

## Anchor selection

MRR of the regularized translator on unseen topics, 20 repetitions. Wins are against random anchors.

| Pair | Anchors `m` | Random | Pivoted QR | Wins | Longest captions |
|---|---:|---:|---:|---:|---:|
| Qwen3.5 to diffusion LLM | 16 | 0.051 | 0.136 | 20/20 | 0.085 |
| Qwen3.5 to diffusion LLM | 128 | 0.371 | 0.616 | 20/20 | 0.542 |
| Qwen3.5 to diffusion LLM | 256 | 0.592 | 0.740 | 20/20 | 0.747 |
| DINOv2 to Qwen3.5 | 16 | 0.038 | 0.043 | 16/20 | 0.048 |
| DINOv2 to Qwen3.5 | 128 | 0.073 | 0.081 | 16/20 | 0.094 |
| DINOv2 to Qwen3.5 | 256 | 0.084 | 0.096 | 16/20 | 0.102 |

Between the language models, pivoted QR won all 20 repetitions at each of the five budgets. From vision to text, choosing the longest captions was better than pivoted QR at every budget.

**A perfect anchor fit does not predict transfer.** With 256 anchors from a single topic and rank `m - 1`, the relative error was `4e-14` on the anchors and `1.97` on unseen topics, where predicting the mean gives 1. This is the situation of `AdapterTransfer.anchor_rank_deficiency_ood_catastrophe`: anchors that do not span the space leave a direction free, and an orthogonal map with zero anchor loss can reflect it.

**Label-free error detector.** The residual fraction $\rho_\perp(x)$ is the share of the centered input outside the anchor span. The table gives its Spearman correlation with the translation error for 128 random anchors.

| Pair | Residual, all inputs | Residual, unseen topics | Input norm, all inputs | Input norm, unseen topics |
|---|---:|---:|---:|---:|
| Qwen3.5 to diffusion LLM | 0.47 | 0.66 | 0.48 | -0.06 |
| DINOv2 to Qwen3.5 | 0.09 | 0.23 | 0.44 | 0.39 |

The detector is useful between the language models on unseen topics. From vision to text the input norm alone predicts the error better.

## Weight space: matching neurons and compressing checkpoints

Networks `1024 → h → 7` were trained on Qwen3.5 features. Neurons were matched by the correlation of their activations. For each setting, principal components were fitted to 18 networks and applied to held-out ones, 24 networks in four folds. The table shows ReLU networks; `k = 0` is the mean network.

| Width `h` | Components `k` | Accuracy, raw | Accuracy, matched | KL, raw | KL, matched | Held-out variance explained, matched |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0 | 25.4 % | 77.1 % | 1.488 | 0.378 | 0.0 % |
| 8 | 4 | 44.6 % | 80.7 % | 1.285 | 0.310 | 10.4 % |
| 16 | 0 | 63.8 % | 85.9 % | 1.438 | 0.111 | 0.0 % |
| 16 | 4 | 62.1 % | 85.8 % | 1.343 | 0.111 | 3.5 % |
| 16 | 12 | 64.4 % | 85.7 % | 1.156 | 0.115 | 7.3 % |

Matching neurons reduced the KL divergence of the mean network at width 16 by a factor of 13. Permutations are exact symmetries of such a network (`ThetaWeightSpace.mlpEval_perm_invariant`), and averaging unmatched copies can destroy the function (`ThetaWeightSpace.relu_neuron_swap_merge_nogo`). The collapse was limited to narrow networks. At 128 neurons the naive midpoint of two networks lost about one point, 86.3 % against 87.3 %.

The code itself adds almost nothing. At width 16 the mean network reached 85.9 %, and 1 to 12 components gave 85.7 % to 85.9 %. Twelve components explained 6 % to 18 % of the held-out variance over all four settings. Copying the nearest trained network was more accurate than any reconstruction. Independently trained networks for this single task therefore showed no shared low-dimensional weight manifold.

## Autoregressive and diffusion language models

Translators from `Qwen3.5-0.8B` to `Qwen3-0.6B-diffusion` were fitted on 400 Wikipedia captions and tested on 800 GSM8K and ARC prompts. Step count is the Spearman correlation of a transplanted probe with the number of solution steps.

| Layers | MRR | Step count, transplanted | Step count, native |
|---|---:|---:|---:|
| 0 → 0 | 0.998 | 0.130 | 0.203 |
| 6 → 8 | 0.511 | 0.358 | 0.452 |
| 15 → 16 | 0.120 | 0.312 | 0.519 |
| 24 → 28 | 0.246 | 0.073 | 0.352 |

- **Retrieval is mostly lexical.** Layer 0 is the static token embedding and already gives MRR 0.998. A high retrieval score is no evidence of shared reasoning.
- **Coarse features transfer, difficulty does not.** Telling mathematics from science reached 96.4 % after whitened transplantation (native 99.8 %). ARC Easy against Challenge reached 50.9 % (native 58.1 %, majority 50.8 %).
- **One backbone does not replace two.** Averaging head A with a transplanted head B changed seven-way topic accuracy by +0.5 points [-0.2, +1.2] relative to head A alone. On GSM8K problems with at least four steps it lost 4.4 points [-7.3, -1.6]. `ThetaWeightSpace.hive_single_backbone_merge` assumes exactly related representations.

Both language models belong to the Qwen family, so this is not a test of independently developed models.

# Part II: block repair and routed specialists

## Setup of the repair experiment

The projection `W_down` of one MLP in `SmolLM2-135M` (30 layers, width 576) was set to zero. It was refitted in closed form from the activations of `SmolLM2-360M` (32 layers, width 960). Both models use the same tokenizer. Calibration used 12,288 tokens and evaluation 4,608 tokens from Python code, GSM8K and encyclopedic prose. None of the 4,348 evaluation 13-grams occurs in the calibration text.

Unless stated otherwise, every donor map was fitted on activations of the intact model at the same layer. Recovery is one minus the ratio of the KL divergence from the intact model after repair to that before repair. The intact perplexity (PPL) is 15.41.

## Which layers matter

| Layer | 0 | 2 | 8 | 11 | 12 to 19 | 27 | 28 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KL | 8.705 | 0.392 | 0.514 | 2.520 | 0.075 to 0.103 | 0.157 | 0.616 | 1.526 |
| PPL | 92,044 | 21.76 | 25.57 | 183.91 | 16.07 to 17.09 | 17.96 | 28.25 | 70.17 |

The ends are fragile and the middle is redundant, with a sharp exception at layer 11. Its MLP writes a massive activation at position 0: median norm 19,688 there against 28.9 at other positions, with coordinate 507 reaching 20,150. The top 1 % of tokens hold 99.94 % of the energy of the MLP output. Recovery at this layer therefore measures a positional signal, not a semantic one.

## Recovery and controls

Recovered KL in percent. The damaged model is 0 and a ridge fit to stored activations of the intact model is 100.

| Method | ℓ = 2 | ℓ = 11 | ℓ = 15 | ℓ = 27 | Block 14 to 16 |
|---|---:|---:|---:|---:|---:|
| Donor, MLP jump, ridge, 3-layer window | 66.5 | **98.6** | 62.9 | 44.4 | 69.5 |
| Donor, MLP jump, whitened Procrustes | 65.5 | 96.0 | 66.3 | **60.8** | 72.9 |
| Donor, full residual state | 61.5 | 98.1 | 57.6 | 40.1 | 71.0 |
| Label-free tail KL, 40 steps after the window fit | 72.6 | 98.3 | 62.8 | 44.9 | 69.9 |
| *Control:* own input, no donor | **75.3** | 79.1 | **72.0** | 43.2 | **78.0** |
| *Control:* donor with random weights, 3-layer window | 46.3 | 65.5 | 31.3 | 12.6 | 40.3 |
| *Control:* donor activations assigned to shuffled tokens | 22.1 | 15.6 | 15.4 | 3.5 | 19.1 |
| *Control:* token fine-tuning, 40 steps, no donor | 32.3 | 50.3 | -10.8 | 1.4 | 9.9 |
| Map taken from layer ℓ - 1 | 38.3 | 25.6 | 3.5 | -7.9 | 12.6 |

- **Layer 11.** The closed-form repair took 12.7 s without gradient steps and lowered PPL from 183.91 to 15.97. Forty steps of token fine-tuning ended at 49.34.
- **Random weights already recover much.** A randomly initialized donor with the same tokenizer reached 46.3 % at layer 2 and 65.5 % at layer 11. The trained donor adds 20 to 33 points at every site, and only this difference can be credited to its training.
- **The own input is the stronger baseline on smooth layers.** A ridge map from the model's own input to the lost jump beat every closed-form donor method at layer 2, layer 15 and block 14 to 16, and also the tail KL variant. The donor was better at layers 11 and 27.
- **Tail KL.** Tuning without token labels gained 6.1 points at layer 2 and between -0.3 and +0.5 points elsewhere.
- **Neighboring layers.** A map calibrated at layer ℓ - 1 did not transfer to ℓ. Pooling three earlier layers gave -104.2 % on the block, which is worse than no repair.

**Lower perplexity is not repair.** At layer 15, token fine-tuning reached PPL 15.06, below the intact model, while its KL to that model grew.

## Two protocol pitfalls

**The skip stream inflates $R^2$.** At layer 15, regression on the full residual state gave $R^2(h) = 0.991$ on held-out calibration blocks. The MLP jump implied by the same prediction had $R^2(\hat\Delta) = -4.94$ on the calibration data. `ProtocolAndSuperposition.skip_stream_mse_illusion` gives the mechanism in its simplest form. If $u$ is orthogonal to $\Delta$ and $\lVert u\rVert^2 \ge (4/\varepsilon - 1) \lVert\Delta\rVert^2$, even the inverted jump $\hat\Delta = -\Delta$ leaves a relative squared error of at most $\varepsilon$ in the full state. The jump alone then has $R^2 = -3$ (`inverted_jump_r2`). The theorem uses the zero baseline, the measurements use the mean. The consequence for KL was smaller than for $R^2$: the final projection onto the block's own features removed much of the error.

**Two zero factors do not train.** If a repair is factorized as $W_{\text{down}} T$ and both factors start at zero, the squared loss has derivative zero in every joint direction (`joint_factor_loss_stationary`). This is a statement about the protocol. The campaign fitted the factors in closed form and did not measure it. One factor must start away from zero.

## Three specialists with layerwise routing

Three copies of `SmolLM2-135M` were tuned on mathematics, code and science for 160 steps each. Only the MLPs of layers 8 to 22 were trained; all other parameters stayed identical. The routed system mixes the top two of three specialists per token and layer. Active parameters are counted analytically. The implementation evaluates all specialists, so no speed is claimed.

| System | Active parameters | PPL math | PPL code | PPL science | Code tasks passed |
|---|---:|---:|---:|---:|---:|
| Base 135M | 134.5M | 7.574 | 7.497 | 8.213 | 6/22 |
| Specialist of the domain | 134.5M | 3.792 | 7.545 | 5.147 | 5, 7, 8 of 22 |
| Midpoint, math and permuted code | 134.5M | 961 | 2,533 | 2,939 | 0/22 |
| Midpoint, math and code | 134.5M | 4.199 | 7.370 | 7.634 | 7/22 |
| Dense average of three | 134.5M | 4.606 | 7.434 | 5.738 | 8/22 |
| Logit ensemble of three | 403.5M | 4.821 | 7.506 | 5.746 | 8/22 |
| Top-2 routing, cosine | 174.3M | 4.396 | 7.535 | 5.195 | 8/22 |
| Top-2 routing, linear | 174.3M | **3.880** | 7.648 | **5.170** | 7/22 |
| Dense 360M | 361.8M | 5.579 | **5.537** | 6.854 | **16/22** |

Share of the specialist's gain in log-perplexity that each system keeps:

| System | Math | Science |
|---|---:|---:|
| Top-2 routing, linear | 96.7 % | 99.1 % |
| Top-2 routing, cosine | 78.6 % | 98.0 % |
| Dense average of three | 71.9 % | 76.8 % |
| Logit ensemble of three | 65.3 % | 76.4 % |
| Dense 360M | 44.2 % | 38.7 % |

- **Permuted copies cannot be averaged.** Permuting the neurons of the code specialist changed no logit by more than `1.4e-04`, at a maximum logit of 44.3. Averaging this copy with the math specialist destroyed the model, while the same average without the permutation worked. `ThetaWeightSpace.relu_neuron_swap_merge_nogo` proves the effect for a ReLU network; SmolLM2 uses SwiGLU blocks.
- **Routing keeps specialist gains.** On math and science the linear router stays close to the specialists and is ahead of the dense average, the ensemble and the 360M model. These domains share the question format of the training data, which the 360M model was not tuned on.
- **Executable code shows the limit.** The benchmark has 22 Python functions for physical and mathematical formulas, each run against assertions. The routed systems passed 7 and 8, the 360M model 16. The code specialist did not improve held-out code (7.545 against 7.497), so there was no code gain to route. The result is consistent with a capability limit of the shared 135M trunk. With one run and 22 tasks it does not establish one.

# Limits

- Each campaign is one run on one machine. The specialist experiment has one training seed per domain.
- Training data of the pretrained models probably contains Wikipedia, the Python standard library and possibly GSM8K. Absolute perplexities are optimistic; the comparisons use the same evaluation text for all systems.
- The training of `Qwen3.5-0.8B` very likely included images. Only `DINOv2-base` never saw text.
- Topic labels were assigned by a language model from the captions and not checked against the images.
- In the specialist experiment, evaluation and training text share a few sequences of 13 tokens: 154 of 6,129 for mathematics, 2 of 5,987 for code and 51 of 6,115 for science.
- ARC-Easy accuracy lay between 24 % and 32 % for every system in Part II, close to chance, and is not used for conclusions.

# Reproduction

The [companion tests](verify/README.md) check the algebraic statements on synthetic data and do not repeat these measurements. The scripts, topic labels, splits and saved results behind the tables are in [`benchmarks/`](benchmarks/README.md). The following command needs neither model weights nor packages and compares every table of this report with the saved results:

```bash
python3 entries/platonic-representations/benchmarks/check_saved_results.py
```

Repeating the measurements requires the model weights. The commands and the model and dataset identifiers are in [`benchmarks/README.md`](benchmarks/README.md).
