# Conductor descent and exact exclusions for Legendre pairs

Benedek Blackthorn · Version 1.0.0 · Reserved Zenodo DOI `10.5281/zenodo.25343839`

When can a search for Legendre pairs over the complex `k`th roots of unity be reduced to a prime alphabet? On the cyclic group of order 24, for instance, allowing 25th or 125th roots gives no new normalized pairs. The [proof at order 24](formal/ConductorDescent/Applications/AtTwentyFour.lean) covers every positive power of five. The same 405,504 ordered pairs, in 34 classes, occur for each power.

The [proof guide](formal/README.md) explains the general descent theorem and its exceptions. The [component map](formal/proof-component-map.json) links 123 Lean proofs to 91 of the 362 original claims. Eight claims have explicit outside premises. The general bound on residue set sizes at order 29 relies on the written argument and exhaustive searches.

## Building and reading the proofs

Run the [build commands](formal/README.md#build) from `formal/`. The project uses Lean 4.37.1 and builds its pinned Mathlib from source. The [19 Comparator configurations](formal/README.md#comparison-statements) select 89 statements. The [theorem index](formal/formalization.yaml) gives their hypotheses, conclusions and locations in the article and supplement. Palomar registration is deferred for this edition.

## Rights and notices

Copyright © 2026 Benedek Blackthorn.

You may use Benedek Blackthorn's Lean code, Lake files, toolchain specification and Comparator configurations under either the [Apache License 2.0](LICENSE) or the [MIT License](LICENSE-MIT). The only change to the supplement's `formal/` directory is the `project.license` field in [formalization.yaml](formal/formalization.yaml), which declares Apache-2.0 for this repository. The documentation, metadata and proof component map remain under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

The two digit lists in [TernaryExamples.lean](formal/ConductorDescent/Further/AtFortyFour/TernaryExamples.lean) come from the first data row of `pares/ternary_LP_44.txt` by Erik-Josué Moreno-Mejía and Hugo Jiménez-Hernández. The [source deposit](https://doi.org/10.5281/zenodo.24526883) lists the [MIT License](LICENSE-MIT). Dependencies retain their own terms.
