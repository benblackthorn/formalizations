# Defect gaps and limiting shares for tensor powers of Butson matrices

Explicit matrices with eighth and twelfth roots illustrate different growth rates of rational and real defect. At order twenty-five a fifth-root example has a positive limiting rational share. These claims distinguish the share from the difference divided by the square of the order.

The selection covers Propositions 7, 8, 9 and 12 of [Rational and real defects of Butson Hadamard matrices at a fixed level](https://doi.org/10.5281/zenodo.25658080). An ordinary tensor word uses copies of a single seed. For fixed q, Proposition 8 attaches the Fourier matrix of order q once to the whole power. Proposition 9 attaches a copy at each site. Least-level assertions have the height restrictions in the corresponding statements. The results refer to phase tangents and require no assumption about a local analytic parametrization.

## Statements

The real and rational defects are the dimensions of the real and rational solution spaces of the linearized row orthogonality equations. Dephasing sets a marked row and column to zero. A least level includes the Hadamard condition and allows multiplication of rows and columns by phases of modulus one.

### Proposition 7 (`ButsonDefectPowers.quadraticDirection`)

For any real Hadamard matrix K of positive order m and the displayed order-six seed U, the tensor K⊗U has exact level eight and dephased dimensions 10m²−7m+1 and 7m²−7m+1. Their difference is N²/12 for N=6m. The construction includes every m=2^r, r≥0.

### Proposition 8 (`ButsonDefectPowers.eighthTensorPowers`)

The ordinary powers of the eighth-root seed of order N=6^r have full real and rational equivalents √3 N²/(4√(πr)) and 27N²/(4πr³). Both full and dephased rational shares are asymptotic to 9√(3/π)r^(−5/2). These two share equivalents also hold after attaching one Fourier factor F_q at a fixed positive multiple q of eight. The resulting system has least level q even at height zero.

### Proposition 9 (`ButsonDefectPowers.twelfthRootPair`)

For ordinary powers of the twelfth-root seed with N=6^r, full real defect is asymptotic to √3 N²/(4√(πr)) and full rational defect is O(N²r^(−15/2)). The full and dephased shares are O(r^(−7)). This bound also holds for powers of the seed tensored at each site with F_q for any fixed positive multiple q of twelve. Those inflated powers have exact level q for every r≥1.

### Proposition 12 (`ButsonDefectPowers.quinticProfile`)

For the fifth-root seed with the transposition (0 1) in outer row 1, the normalized full real and rational defects tend to 1/10 and 1/6635520. Their rational share tends to 1/663552, also after dephasing at any common row and column word at each height. The seed maximizes the limiting normalized absolute gap among the order-25 block profiles with one independently chosen permutation per outer row.

## Checking the selection

Keep this directory next to the complete `formal` directory. Run `lake build` here with the pinned Lean toolchain. The Challenge states the questions and leaves placeholders for the comparisons. The Solution imports the project proofs. The Comparator configuration lists each theorem in the selection. The Examples file applies each selected result to concrete data.

The author offers the Lean project under the Apache License, Version 2.0 and under the MIT licence.
