# Integral complements of cyclic ternary Legendre words

Benedek Blackthorn · Companion formalization for *A census of cyclic ternary Legendre pairs through length 50 and at length 56* (Version 1.0.0, 9 December 2026, [DOI 10.5281/zenodo.24992746](https://doi.org/10.5281/zenodo.24992746)).

An integral complement of a cyclic ternary word is a row of Eisenstein integers that satisfies the pair equations at every nonzero shift and the energy equation 2n at shift zero. This project proves that such a complement is a ternary mate when all its coefficients are 1 modulo 1 − ω. At lengths n ≡ 2 (mod 3), it is a ternary mate up to a common sign when its residues are invariant under a reflection, or when some positive power of three is −1 modulo n. Hence a length-50 word has a ternary mate exactly when it has an integral complement. A single-word inert-prime obstruction at length 47 is the fifth statement. The exhaustive census and unrestricted nonexistence results at lengths 47, 50 and 56 are computational and sit outside this five-statement formalization.

- Statements: [palomar/Challenge.lean](palomar/Challenge.lean)
- Verification guide: [palomar/README.md](palomar/README.md)
- Proof library guide: [formal/README.md](formal/README.md)
- Lean toolchain: `leanprover/lean4:v4.36.0` (canonical Mathlib pinned in `palomar/lake-manifest.json` and `formal/lake-manifest.json`)

On Linux with Elan, Git and bubblewrap installed, build and compare the statements from this project directory:

```sh
cd palomar && lake exe cache get && lake build Challenge Solution && lake comparator --config comparator.json
```

The comparator ends with `Your solution is okay!`. The verification guide explains what it checks.

The Palomar edition uses the [Apache License 2.0](LICENSE). You may also use these sources under the [MIT License](LICENSE-MIT).
