# The first defect gap in complex Hadamard matrices and a count at order eight

At order six, eight is the least exact level at which real and rational defects can differ. The exhibited matrix has gap three. Assuming the known classifications through order five, six is the first possible order. Among 143 supplied order-eight tables, 42 have a positive gap. The comparison gives the gap histogram and the counts at each exact level.

The small-order classifications describe matrices up to equivalence. They do not by themselves say when restricting the phase velocities to rational numbers reduces the dimension. The first comparison locates this change in alphabet size. A separate count measures how often it happens on a published finite list.

## Setting

A complex Hadamard matrix is a square matrix with entries of modulus one and pairwise orthogonal rows. Give each entry its own phase velocity and linearize the row orthogonality equations. The real defect is the dimension of their real solution space. The rational defect is the dimension over the rationals of the solutions with rational coordinates. Fixing one row and one column gives the dephased versions. The gap is the real defect minus the rational defect.

The exact level is the least positive integer q for which multiplying the rows and columns by phases makes every entry a qth root of unity. The comparison includes full defects and dephased defects with independent choices of the distinguished row and column. The table calculation reads the 64 entries of each exponent table in row order as octal digits, including leading zeros.

## What the comparison checks

[Rational and real defects of Butson Hadamard matrices at a fixed level](https://doi.org/10.5281/zenodo.25658080), version 1.0.0. Section 5.1, after the proof of Proposition 6, and the matrix in Section 1.

- [`level_verified`](ButsonMinimaChallenge.lean#L713) At every unit parameter the order-four family has equal defects. Prime Fourier matrices have zero dephased defects. A vanishing sum of pth roots has length divisible by p for prime p. At order six, neither five nor seven is attainable, smaller levels than eight cannot give a gap, and the displayed seed has gap three at exact level eight.

- [`order_verified`](ButsonMinimaChallenge.lean#L717) If the stated classifications in orders two through four and order five hold, both dimensions agree below order six. The explicit example then makes six the least positive order with a strict gap.

- [`catalogue_answer`](ButsonMinimaChallenge.lean#L721) All 143 supplied tables pass the entry, orthogonality, exact level and defect tests. Gaps from zero through five have frequencies 101, 19, 4, 6, 10 and 3. Exactly 1, 14 and 128 tables have levels two, four and eight, respectively.

The least-level result and the 143 table checks are unconditional. The least-order result takes the two low-order classifications as hypotheses. Completeness and inequivalence of the catalogue are external to the count.

## Inputs

- Robert Craigen, [Equivalence classes of inverse orthogonal and unit Hadamard matrices](https://doi.org/10.1017/S0004972700029506). Theorem 1 provides the assumption BHMinimality.craigen about orders two through four.

- Uffe Haagerup, *Orthogonal maximal abelian \*-subalgebras of the n × n matrices and cyclic n-roots*. Operator Algebras and Quantum Field Theory, 1997, pp. 296–322. The order-five classification is the assumption BHMinimality.haagerup.

- P. H. J. Lampio, P. R. J. Östergård, Ferenc Szöllősi, [Orderly generation of Butson Hadamard matrices](https://doi.org/10.1090/mcom/3453). Table 2 gives the classification behind the class count. The Lean calculation ranges over the supplied list.

- P. H. J. Lampio, P. R. J. Östergård, Ferenc Szöllősi, [Dataset for Orderly Generation of Butson Hadamard Matrices](https://doi.org/10.5281/zenodo.2585766). BH-8-8.txt supplies the representatives under CC BY 4.0. The Lean transcription removes the headers, encodes each table in octal, and adds computed levels and dimensions. The data retain their licence.

## Reproduce the comparison

This selection uses the proofs in the version 1.0.0 supplement. The comparison files were prepared after publication. They complement the three selections shipped with the paper.

Keep the [proof library](../formal/README.md) beside this directory. Use the pinned Lean 4.37.1 toolchain. From this directory run `lake build` for the solution and `lake build ButsonMinimaChallenge` for the statements.

The [Challenge](ButsonMinimaChallenge.lean) defines the mathematical objects and leaves the selected propositions to be proved. The [Solution](ButsonMinimaSolution.lean) imports the existing proofs separately. [Comparator](comparator.json) checks their agreement. The [metadata](formalization.yaml) identifies the scope, sources and review.

Benedek Blackthorn offers the original Lean code under [Apache-2.0](../LICENSE) or [MIT](../LICENSE-MIT). The [catalogue data](https://doi.org/10.5281/zenodo.2585766) retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
