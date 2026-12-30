# Candidate Isolation, Ranking and Graph Mass in the X Recommendation Algorithm (`XAlgoAudit`)

A formal specification audit of **[xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/303c941ad2758d42e51c1224782d25782e9dcdb6)** at commit `303c941ad2758d42e51c1224782d25782e9dcdb6` (2026-12-24). The library contains **438 verified proofs** in Lean 4 and Mathlib `v4.33.1`. All proofs use only standard Lean axioms, with no `sorry`, `native_decide` or `bv_decide`.

A candidate can be independent of its peers in the attention model and still depend on them at scoring time. We follow that distinction through the recommendation pipeline. The proofs identify the hypotheses under which isolation, positive semidefiniteness, row accounting and mass conservation hold. The [witness report](FINDINGS_AND_WITNESSES.md) maps each result to the pinned source and separates exact counterexamples from floating-point measurements.

The [upstream repository](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/LICENSE) is licensed under Apache-2.0. All Lean specifications, proofs, documentation and [cleanroom C++17 tests](verify/) in this entry are original work released under the [MIT License](LICENSE).

## Module Overview

| Module | Proofs | Scope |
|---|---:|---|
| [`XAlgoAudit/Basic.lean`](XAlgoAudit/Basic.lean) | 0 | Shared arithmetic and tactic imports |
| [`XAlgoAudit/PhoenixIsolationAndHash.lean`](XAlgoAudit/PhoenixIsolationAndHash.lean) | **49** | Attention masks, reindexing, hash signatures and retrieval geometry |
| [`XAlgoAudit/ValueModelAndDPP.lean`](XAlgoAudit/ValueModelAndDPP.lean) | **64** | Head fusion, score transforms, weighted Gram matrices and greedy pivots |
| [`XAlgoAudit/CandidatePipelineAndHydration.lean`](XAlgoAudit/CandidatePipelineAndHydration.lean) | **48** | Positional updates, failure semantics, filtering and selection |
| [`XAlgoAudit/HomeMixerAndThunder.lean`](XAlgoAudit/HomeMixerAndThunder.lean) | **67** | Author diversity, deduplication, ad placement and timeline retention |
| [`XAlgoAudit/VisibilityFilteringLattice.lean`](XAlgoAudit/VisibilityFilteringLattice.lean) | **52** | Stable rule priority, verdicts, projections and deadlines |
| [`XAlgoAudit/SafetyLabelStoreAndCache.lean`](XAlgoAudit/SafetyLabelStoreAndCache.lean) | **59** | Byte framing, presence, wrapping expiry, invalidation and ledger budgets |
| [`XAlgoAudit/UserCredGraphMass.lean`](XAlgoAudit/UserCredGraphMass.lean) | **47** | Graph flow, teleport support, iteration and snapshot checks |
| [`XAlgoAudit/SimClustersAndCalibration.lean`](XAlgoAudit/SimClustersAndCalibration.lean) | **52** | Sparse geometry, isotonic calibration and aggregation |
| **Total** | **438** | **438 public source proofs and 0 private helpers** |

[`Axioms.lean`](Axioms.lean) contains exactly one check for each of the 438 exported theorems. There are no additional exported proof projections. The [environment audit](../../scripts/verify_all.sh) also inspects generated and private theorem and definition constants. Its kernel totals therefore differ from the source count.

## Key Mathematical & Systems Findings

### Candidate isolation depends on the key mask

With a fixed context and history-plus-self attention, selecting one candidate after any number of modeled blocks agrees with evaluating that candidate alone (`Phoenix.batch_compilation`, `Phoenix.batch_singleton`). In [`phoenix/xrex/pallas/ranker_attention_v2.py:219–254`](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/phoenix/xrex/pallas/ranker_attention_v2.py#L219-L254), the inference history loop admits an entire tile. With 126 context rows and two candidates, changing value 126 from 0 to 128 changes row 127 from 0 to 1 under equal logits. The isolated result stays 0 (`Phoenix.mixed_tile_leak`, `Phoenix.mixed_tile_score`). This example concerns the grouped-query attention (GQA) inference path. Even with perfect isolation, centering future time in [`xai-value-model/scoring.rs:355–369`](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs#L355-L369) changes the first centered value from 0 to −10 seconds when the batch grows from [10] to [10,30].

### A pairwise cutoff can destroy positive semidefiniteness

In the determinantal point process (DPP) model, diagonal quality weighting preserves the Gram representation (`DPP.weighted_psd`). In [`vm-ranker/dpp.rs:140–155`](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/dpp.rs#L140-L155), the norm-product cutoff applied to the three scalar embeddings 1/2048, 1/2048 and 1 removes only the first pair's similarity. With the assigned unit similarity diagonal, the determinant is **−1** (`DPP.cutoff_indefinite`). Both small duplicates can survive. Separately, rounding the norm of [1,2] to binary32 changes the second selection decision as the quality parameter increases from 0.65 to 0.9.

### A correct row count can hide a wrong association

The length guard in [`candidate-pipeline/hydrator.rs:43–81`](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/candidate-pipeline/hydrator.rs#L43-L81) accepts two replies with reversed IDs. A positional score update gives ID 1 the score 90 intended for ID 2 (`Pipeline.equal_length_crosswire`). A related identity problem occurs in [`thunder/posts/post_store.rs:207–235`](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/thunder/posts/post_store.rs#L207-L235). A conflicting duplicate replaces the payload before the index is updated. Author 7's original-post queue can then resolve to a reply by author 9 (`Thunder.wrong_author`).

Deletion markers also have a lifetime independent of the payload. With retention 100 and two deletions of the same ID at times 100 and 300, trimming at time 300 clears the rejection while leaving the second marker in the queue (`Thunder.duplicate_delete_release`, [`thunder/posts/post_store.rs:576–590`](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/thunder/posts/post_store.rs#L576-L590) and lines 645–651).

### Teleport support determines mass conservation

For incoming edge mass $D$, on-graph teleport weight $P$ and jump probability $a$, the missing mass after one arithmetic step is $(1-P)(1-(1-a)D)$ (`Cred.lossIdentity`). In [`user-cred-v2/UserCredV2App.scala:157–192`](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/user-cred-v2/UserCredV2App.scala#L157-L192) and lines 320–374, an absent author can receive normalized weight before restriction to the graph. With $P=D=1/2$ and $a=1/5$, the two surviving masses sum to **0.7** (`Cred.graphLeak`). This falls below the default snapshot minimum of 0.99.

The [complete findings](FINDINGS_AND_WITNESSES.md) also cover signed-score inversion, compressed ad gaps, repeated deletions, tied visibility notices, cache timing, approximate cosine, calibration endpoints and post-flush extrema. The audit models selected operations at the pinned revision. It gives no estimate of production frequency or end-to-end equivalence.

## Verification

Run from the collection root with the pinned Lean toolchain, Python 3.11 or later, Make and a C++17 compiler.

```bash
lake exe cache get
lake build XAlgoAudit
bash scripts/verify_all.sh entries/x-recommendation-algorithm
make -C entries/x-recommendation-algorithm/verify test
make -C entries/x-recommendation-algorithm/verify clean
```

The [test guide](verify/README.md) specifies the floating-point assumptions. The host tests need no upstream checkout, accelerator, model weights or running services.

## Open Directions

- Prove a refinement from the tiled attention loops to the row mask for mixed and padded tiles, then compare the compiled kernels on those layouts.
- Bound the effect of rounded norms on greedy pivots and establish a stopping rule that scales with the kernel diagonal.
- Verify that graph restriction and normalization commute under explicit support assumptions. Specify the empty-support case and test it in the distributed job.
- Extend the sequential Thunder model with interleaved insertion, expiry and reset operations, tracking the latest deletion generation per ID.

## Citation

```bibtex
@misc{ioannidis2026xalgorithm,
  author       = {Ioannidis, Nikolaos},
  title        = {Candidate Isolation, Ranking and Graph Mass in the {X} Recommendation Algorithm},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/x-recommendation-algorithm}}
}
```
