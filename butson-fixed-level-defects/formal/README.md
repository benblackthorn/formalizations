# Rational and real defects of Butson Hadamard matrices at a fixed level

Benedek Blackthorn, Independent researcher ([ORCID](https://orcid.org/0009-0004-3906-2919))

## Lean project

The prefix BH stands for Butson Hadamard. BHMain marks the main theorem. After BH, the letters T, P and C stand for theorem, proposition and corollary. Each number agrees with the paper. The tensor construction and individual examples use separate statements.

The entry module [`BHSolution`](BHSolution.lean) imports the results. The [component map](butson-component-map.json) gives the full scope of each result and its proof declaration. The table gives the statements and proofs for the main theorem and twelve numbered results.

| Article | Statement | Proof of the displayed statement |
| --- | --- | --- |
| Main theorem | `BHMainRelative.claim` | `BHMainRelative.Solution.answer` |
| Theorem 1 | `BHT1TensorStatement.claim` | `BHT1TensorStatement.Solution.answer` |
| Proposition 2 | `BHP2Finite.Printed.claim` | `BHP2Finite.Printed.Solution.answer` |
| Proposition 3 | `BHP3Printed.statement` | `BHP3Printed.solution` |
| Theorem 4 | `BHT4Printed.statement` | `BHT4Printed.solution` |
| Corollary 5 | `BHC5Printed.statement` | `BHC5Printed.answer` |
| Proposition 6 | `BHP6.Dita.statement` | `BHP6.Dita.solution` |
| Proposition 7 | `BHP7Printed.statement` | `BHP7Printed.solution` |
| Proposition 8 | `BHPrintedPair.P8.ExactClock.claim` | `BHPrintedPair.P8.ExactClock.answer` |
| Proposition 9 | `BHP9.Printed.ExactEdition.claim` | `BHP9.Printed.ExactEdition.answer` |
| Theorem 10 | `BHT10Inversion.Examples.claim` | `BHT10Inversion.Examples.Solution.answer` |
| Theorem 11 | `BHT11Prescribed.claim` | `BHT11Prescribed.Direct.answer` |
| Proposition 12 | `Butson.Quintic.quinticProposition` | `BHPrintedPair.Transfer.Quintic.Solution.answer` |

The [additional declarations](BHFurtherConformance.lean) connect the 26 further statements to their proofs. The minimal order statement assumes the classifications through order five. The description of the whole local solution set assumes a reconstruction theorem. The [order-eight list](BHCatalogueListStatement.lean) uses the published representatives as data. Lampio, Östergård and Szöllősi supply these in [Dataset for Orderly Generation of Butson Hadamard Matrices](https://doi.org/10.5281/zenodo.2585766) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We removed the headers and read each row of the file as an octal numeral. The code licences do not replace the data licence.

The transposition in block zero in Theorem 11 gives both the initial gap and the limiting density. The [statement](BHT11SwapDensityStatement.lean) fixes the same seed and primitive root throughout. The [initial bound](BHT11SwapGap.lean) uses independent directions from [invariant lines](BHT11SwapLines.lean). The [limit proof](BHT11SwapDensity.lean) compares two products of generators and applies the finite group average. The level-eight example uses both conclusions.

For Theorem 1, [the order-ten example](BHT1SeedWitness.lean) realizes the dimension gap and the finite determinant hypothesis together for both versions of the theorem.

## Comparison projects

The three comparisons share this proof library. `level` covers the main theorem, the tensor law, the alternating group construction and the least alphabet. `seeds` treats the order-ten seed, the tower, Fourier inflation, the Diţă family and inversion. `powers` gives the four remaining statements on the explicit examples. Each comparison has its own statement file. Its solution file imports the proofs from this directory.

## Build

Use Lean 4.37.1 and the Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` recorded in [the lock file](lake-manifest.json). From this directory, in a separate working copy, run

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake --no-cache --keep-toolchain build BHSolution
```

Use a machine with enough memory for Mathlib. Limit concurrent processes at the operating-system level. A successful build produces the object files for the requested target. The separate kernel checks permit only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone gives no independent kernel verdict or registry comparison.

## Licence

Benedek Blackthorn offers this Lean project under the MIT licence or the Apache License, Version 2.0. Its dependencies retain their own terms.
