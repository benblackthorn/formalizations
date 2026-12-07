# An upper bound of exp(O(n²/log n)) on the number of Hadamard matrices

Benedek Blackthorn

Version 1.1.0. DOI [10.5281/zenodo.24952985](https://doi.org/10.5281/zenodo.24952985).

Lean 4.36.0 proofs of the main results of *An upper bound of exp(O(n²/log n)) on the number of Hadamard matrices*, version 1.1.0 (DOI [10.5281/zenodo.24952985](https://doi.org/10.5281/zenodo.24952985)). The full Zenodo deposit holds the cold replay receipt, verification controls and detailed proof-route notes.

## Main results

| Printed result | Lean declaration | Palomar entry |
| --- | --- | --- |
| Theorem 3.1 | `HadamardCount.Counting.multiscale_bound` | [Counting](Challenge.lean) |
| Theorem 3.3 | `HadamardCount.Counting.single_scale_bound` | [Counting](Challenge.lean) |
| Theorem 3.4 | `HadamardCount.Counting.butson_cyclotomic_bound` | [Counting](Challenge.lean) |
| Proposition 4.1 | `HadamardCount.Sharpness.singular_gram_lower_bound`, `HadamardCount.Sharpness.trace_cap_lower_bound` | [Counting](Challenge.lean) |
| Theorem 4.4 | `HadamardCount.PartialHadamard.partial_hadamard_count` | [Counting](Challenge.lean) |
| Theorem 5.1 | `HadamardCount.Listing.Machine.listing_theorem` | [Listing](ListingChallenge.lean) |

The library (`HadamardCount/Results.lean`) also proves Definition 2.1, Lemma 2.2, Proposition 2.3, Corollary 2.4, the existence direction of Theorem 1.1 of Letwin, Reis and Rothvoss, the four counts of Section 3.3, Lemmas 4.2 and 4.3, the power-height limit of Theorem 4.4, and the conditional normalizations of Remark 4.5.

## Build

Requires Lean `v4.36.0` (`lean-toolchain`) and the Mathlib revision pinned in `lake-manifest.json`. From this directory:

```sh
lake exe cache get
lake build HadamardCount Solution
lake build Challenge ListingChallenge
```

All checked proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Palomar entries

`Challenge.lean` imports only Mathlib and states the six counting, sharpness and partial Hadamard results (`comparator.json`, `formalization.yaml`). `ListingChallenge.lean` imports only Mathlib and states Theorem 5.1 (`comparator-listing.json`, `listing/formalization.yaml`). `Solution.lean` re-exports `HadamardCount.Results` as the shared proof library for both entries.

## Module tree

| Folder | Role |
| --- | --- |
| `HadamardCount/Statements/` | Proof-free statement modules for Sections 2 to 5 and machine contracts |
| `HadamardCount/GramMatrix/` | Shared Hadamard and sign-matrix basics |
| `HadamardCount/LatticePoints/` | Section 2: Definition 2.1, Lemma 2.2, Proposition 2.3, Corollary 2.4, `Density/`, `Gaussian/` and `PenalizedMaximizer/` |
| `HadamardCount/Counting/` | Section 3: `Multiscale/` (Theorem 3.1), `SingleScale/` (Theorem 3.3), `Cyclotomic/` (Theorem 3.4) and `Applications/` (Section 3.3) |
| `HadamardCount/Sharpness/` | Section 4.1: Proposition 4.1 |
| `HadamardCount/PartialHadamard/` | Section 4.2: `Extension/` (Lemma 4.2), `Survival/` (Lemma 4.3), Theorem 4.4 and Remark 4.5 |
| `HadamardCount/Listing/` | Section 5: `Bareiss/`, `Program/`, `Meter/` and `Machine/` (`Code/` and `Proof/`) for Theorem 5.1 |
| `vendor/annals_reverse_minkowski/` | Ported Apache-2.0 reverse Minkowski proof (`Submission.theorem_1_2`; see [PROVENANCE.md](vendor/annals_reverse_minkowski/PROVENANCE.md)) |

## Licence

Apache License 2.0 ([LICENSE](LICENSE)). The vendored reverse Minkowski library keeps its upstream notices in [vendor/annals_reverse_minkowski/NOTICE](vendor/annals_reverse_minkowski/NOTICE).
