# Conductor descent and exact exclusions for Legendre pairs

Benedek Blackthorn · Version 1.0.0 · [Zenodo](https://doi.org/10.5281/zenodo.25343839)

When can a search for Legendre pairs over the complex `k`th roots of unity be reduced to a prime alphabet? On the cyclic group of order 24, for instance, allowing 25th or 125th roots gives no new normalized pairs. The [proof at order 24](formal/ConductorDescent/Applications/AtTwentyFour.lean) covers every positive power of five. The same 405,504 ordered pairs, in 34 classes, occur for each power.

The [proof guide](formal/README.md) explains the general descent theorem and its exceptions. The [component map](formal/proof-component-map.json) links 123 Lean proofs to 91 of the 362 original claims. Eight claims have explicit outside premises. The general bound on residue set sizes at order 29 relies on the written argument and exhaustive searches.

## Building and reading the proofs

Run the [build commands](formal/README.md#build) from `formal/`. The [19 Comparator configurations](formal/README.md#comparison-statements) select 89 statements. The [theorem index](formal/formalization.yaml) gives their hypotheses, conclusions and locations in the article and supplement.

## Relation to the published supplement

The [version 1.0.0 supplement](https://doi.org/10.5281/zenodo.25343839) contains the original Lean sources. [Commit 899872d](https://github.com/benblackthorn/formalizations/tree/899872da72703e2a5189f6db22123efae3c3bd42/prime-cycle-conductor-descent/formal) preserves all 4,601 of its proof and Challenge modules byte for byte.

This revision speeds up finite checks in 16 modules. The new [NatOps.lean](formal/ConductorDescent/Support/NatOps.lean) lets the kernel use natural number operations directly when checking packed counts and field arithmetic. The interval proof groups the sign table into eight blocks. At order 29, the proof extracts fields with a mask and builds ternary columns by repeating shorter blocks. All 14 Challenges, the 19 Comparator configurations and the component map are unchanged.

This checkout uses Lean and Mathlib 4.37.1. The supplement built Mathlib 4.37.0 from source with Lean 4.37.1. The [Mathlib update](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) changes only its `lean-toolchain` file.

The [Lake configuration](formal/lakefile.lean) replaces `lakefile.toml`. It limits how many large checks run at once. The manifest pins the new Mathlib revision, the proof guide gives the build commands and the project metadata records the publication, toolchain and licence.

## Rights and notices

Copyright © 2026 Benedek Blackthorn.

You may use Benedek Blackthorn's Lean code, Lake files, toolchain specification and Comparator configurations under either the [Apache License 2.0](LICENSE) or the [MIT License](LICENSE-MIT). The documentation, metadata and proof component map remain under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

The two digit lists in [TernaryExamples.lean](formal/ConductorDescent/Further/AtFortyFour/TernaryExamples.lean) come from the first data row of `pares/ternary_LP_44.txt` by Erik-Josué Moreno-Mejía and Hugo Jiménez-Hernández. The [source deposit](https://doi.org/10.5281/zenodo.24526883) lists the [MIT License](LICENSE-MIT). Dependencies retain their own terms.
