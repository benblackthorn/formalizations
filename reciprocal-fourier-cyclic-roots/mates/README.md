# Finiteness of Legendre mates with one shore fixed

Fix either row of a ternary Legendre pair of length 1 to 44. There are only finitely many dephased torsion mates, even when all conductors are allowed. The results also treat 49 specified ninth-root classes and 18 circle orbits at length 26.

This project covers Theorem 3.1 of [Finite reciprocal Fourier fibres and the cyclic 14- and 22-root schemes](https://doi.org/10.5281/zenodo.25665597).

Ternary entries are cube roots of unity. The two rows have combined correlation −2 at every nonzero lag. At n > 1 each torsion mate has a common exponent rD for its entries, where 1 ≤ r ≤ 2^(n−1) and D is the product of primes up to 2n. The integer r can depend on the mate. Both shores of each of the 49 named classes have finite full reciprocal fibres. This uses the first declaration even for key 9, omitted by one test in the second.

## Statements

### `FixedShore.allTernaryAndNinth`

Theorem 3.1. Finiteness of dephased torsion mates and the exponent bound for ternary input pairs in the stated range. The same finiteness and the full reciprocal fibre conclusion hold for all 49 named ninth-root classes at length 26.

### `FixedShore.namedPairsAndOrbits`

Theorem 3.1. The tables include 155 ternary pairs. At length 26, 29 ternary-start presentations and six more give 18 circle orbits. At every torsion point on those orbits both shores admit only finitely many torsion mates. The full reciprocal fibres are finite outside a finite set of unit parameters on each circle, at every torsion parameter t with t^12 ≠ 1 in all 35 presentations, and at every torsion parameter on the four orbits containing data rows 17, 18, 26 and 27 (numbered from one).

Read the two statements together. The examples take both shores of the ninth-root key with index 9 and of the first listed ternary pair of length 26. The Challenge includes the finite tables used to identify the rows.

## Build

Keep this directory beside the complete `formal` directory. Run `lake build` here with the pinned toolchain. The default targets build the Solution and its examples. The separate Challenge gives the statements with proof placeholders. The Solution imports the library proofs and applies them to the displayed definitions. The Comparator configuration names the two results.

The author offers this Lean project under the Apache License, Version 2.0 and under the MIT licence. Its dependencies retain their own terms.
