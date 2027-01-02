# Defect computations for fifth-root seeds and the Diţă family

The fifth-root matrix of order ten has zero dephased real and rational defects, while its square has defects 419 and 259. The rational share tends to zero along its tensor powers. This selection also treats Fourier inflation, the Diţă family of order six and the prime inversion family.

The selection covers Proposition 3, Theorem 4, Corollary 5, Proposition 6 and Theorem 10 of [Rational and real defects of Butson Hadamard matrices at a fixed level](https://doi.org/10.5281/zenodo.25658080). The square is the Kronecker square. The fifth-root tower uses ordinary powers of the fixed seed. For fixed q the rth inflated power uses r copies of the Fourier factor. Statements about the Diţă family concern tangent dimensions. They make no assertion about analytic reconstruction.

## Statements

The real and rational defects are the dimensions of the real and rational solution spaces of the linearized row orthogonality equations. Dephasing sets a marked row and column to zero. A least level includes the Hadamard condition and allows multiplication of rows and columns by phases of modulus one.

### Proposition 3 (`ButsonDefectSeeds.isolatedSeedSquare`)

The displayed order-ten seed and its ordinary tensor square have dephased (real, rational) defects (0,0) and (419,259), respectively. Both have exact level five. The square has order 100.

### Theorem 4 (`ButsonDefectSeeds.fifthTensorTower`)

For ordinary powers of the order-ten seed at height r>0, let N=10^r and let c,g be the dimensions of the closed cyclic and joint groups. The dephased real and rational defects at the first word are asymptotic to A N²r^(−c/2) and B N²r^(−g/2), respectively, for constants A,B>0. Here 1≤c≤6 and g−c≥2. The rational share is O(1/log N) and the gap is Ω(N²/(log N)³). Every positive height has exact level five.

### Corollary 5 (`ButsonDefectSeeds.fourierInflation`)

The dephased rational share of the seed powers, multiplied by r^((g−c)/2), tends to b_H>0. For each fixed positive multiple q of five, the same scaling for the rth power of H⊗F_q gives limit b_H/m_q for some positive divisor m_q of q. Every positive height has exact level q.

### Proposition 6 (`ButsonDefectSeeds.ditaDefects`)

For the indicated Diţă family D_6(c) with |c|=1, the dephased real defect at the origin is four. For torsion c the dephased rational defect there is four if c^4=1 and one otherwise.

### Theorem 10 (`ButsonDefectSeeds.defectInversion`)

For prime p≥5 the displayed inversion Fourier block lies in BH(2p,2p), has full defects (9p−3)/2+Γ(p−1) and 5p−1, gap at least 2p−5, and at p=5 dephased (10,5), distinct from the two other order-ten examples.

## Checking the selection

Keep this directory next to the complete `formal` directory. Run `lake build` here with the pinned Lean toolchain. The Challenge states the questions and leaves placeholders for the comparisons. The Solution imports the project proofs. The Comparator configuration lists each theorem in the selection. The Examples file applies each selected result to concrete data.

## Licence

This Palomar snapshot uses [Apache-2.0](../LICENSE), as declared in [formalization.yaml](formalization.yaml). Benedek Blackthorn also offers his original Lean sources, project configuration, Comparator statements and metadata in [seeds/](.) and [formal/](../formal/) under the [MIT licence](../LICENSE-MIT).

The [catalogue data](https://doi.org/10.5281/zenodo.2585766) in [BHCatalogueListStatement.lean](../formal/BHCatalogueListStatement.lean) remain under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Dependencies retain their own licences.
