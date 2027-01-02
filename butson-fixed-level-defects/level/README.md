# Fixed-level infima for rational and real Butson defects

At exact levels 1, 2, 3, 4 and 6 all phase tangent directions are spanned by rational ones. At every other exact level the rational share has infimum zero as the order varies. The tensor index law relates paired powers to compact groups. The other two results give constructions at prescribed levels.

The selection covers Theorem A, Theorem 1, Proposition 2 and Theorem 11 of [Rational and real defects of Butson Hadamard matrices at a fixed level](https://doi.org/10.5281/zenodo.25658080). At level one the full and dephased formulations have different domains. The full real dimension is positive on nonempty matrices. Only the dephased ratio requires an explicit positivity condition. In Theorem A the row and column marks can differ. In Theorem 1 the same word marks the row and the column at each height. Exact level means least alphabet after phase rescaling. The tensor limits compare full dimensions or dimensions after removing the row and column changes as specified. The order-25 seed claim is existential. The printed example has a separate calculation.

## Statements

The real and rational defects are the dimensions of the real and rational solution spaces of the linearized row orthogonality equations. Dephasing sets a marked row and column to zero. A least level includes the Hadamard condition and allows multiplication of rows and columns by phases of modulus one.

### Theorem A (`ButsonDefectLevel.fixedLevelInfima`)

At exact level k, with matrix order varying, the infimum of the rational-to-real full defect ratio is one exactly for k=1,2,3,4,6 and zero otherwise. For positive dephased denominators the same holds for k≥2 (empty domain at level one), and outside those five levels the straight-phase velocity span can be arbitrarily small relative to the real tangent.

### Theorem 1 (`ButsonDefectLevel.tensorIndexLaw`)

For H in BH(n,k) with n≥2, both full and dephased rational shares along paired powers tend to 1/[G:C], interpreted as zero for infinite index. The dephased denominator is eventually positive. If c<g, both shares are asymptotic to b r^((c−g)/2) for the same b>0 for every sequence of common row and column marks. Equality of dimensions at every positive paired height is equivalent to C=G for either pair of dimensions. The same conclusions hold for ordinary powers if G has finite determinant image, with a separate constant.

### Proposition 2 (`ButsonDefectLevel.alternatingGroupConstruction`)

For m>0 and a unit u modulo m, let a be its least nonnegative representative. If gcd(a−1,m)<√m and gcd(a²−1,m)<m, each positive multiple k of m admits a sequence of exact-level-k matrices with kth-root entries, both phase groups finite and full rational share tending to zero. The same conclusion holds for every prime m≥5 and for m=9.

### Theorem 11 (`ButsonDefectLevel.leastAlphabet`)

Over the alphabet μ_q, all Butson matrices have equal rational and real defects exactly when q=1,2,3,4,6. For each other q, each prime p dividing q gives exact-level-q matrices of orders N=q²p^r, r≥0, with gap Θ_q(N²) as r grows and seed gap at least φ(q)(φ(q)−3). There exists an order-25 fifth-root Hadamard matrix H with dephased pair (64,40) at the origin and full gap 24N²/625 for H tensored with r copies of F₅, N=25·5^r, for every r≥0.

## Checking the selection

Keep this directory next to the complete `formal` directory. Run `lake build` here with the pinned Lean toolchain. The Challenge states the questions and leaves placeholders for the comparisons. The Solution imports the project proofs. The Comparator configuration lists each theorem in the selection. The Examples file applies each selected result to concrete data.

## Licence

This Palomar snapshot uses [Apache-2.0](../LICENSE), as declared in [formalization.yaml](formalization.yaml). Benedek Blackthorn also offers his original Lean sources, project configuration, Comparator statements and metadata in [level/](.) and [formal/](../formal/) under the [MIT licence](../LICENSE-MIT). The separate MIT grant is documented in `LICENSES.md` in the [version 1.0.0 supplement](https://doi.org/10.5281/zenodo.25658080).

The [catalogue data](https://doi.org/10.5281/zenodo.2585766) in [BHCatalogueListStatement.lean](../formal/BHCatalogueListStatement.lean) remain under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Dependencies retain their own licences.
