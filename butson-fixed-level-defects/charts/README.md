# Local deformations of an order-six complex Hadamard matrix

An eighth-root matrix of order six has four real dephased tangent dimensions and one rational dimension. Straight phase motions span a line. Two analytic three-parameter families together span the real tangent. A separate conclusion about all nearby labelled solutions assumes a regular reconstruction theorem.

At this matrix a count of freely varying linear phase parameters misses three tangent directions. The two charts identify how those directions arise. They also provide deformations after tensoring with any complex Hadamard matrix of positive order.

## Setting

A complex Hadamard matrix is a square matrix with entries of modulus one and pairwise orthogonal rows. Give each entry its own phase velocity and linearize the row orthogonality equations. The real defect is the dimension of their real solution space. The rational defect is the dimension over the rationals of the solutions with rational coordinates. Fixing one row and one column gives the dephased versions. The gap is the real defect minus the rational defect.

The first row and column stay fixed at one. A straight motion multiplies each entry by exp(i t v) for a fixed velocity v at that entry. The chart for the full local solution set keeps the row and column labels fixed. Lean states the required reconstruction implication explicitly in ButsonCharts.BHRamification.Reconstruction.

## What the comparison checks

[Rational and real defects of Butson Hadamard matrices at a fixed level](https://doi.org/10.5281/zenodo.25658080), version 1.0.0. Section 1 and Sections 5.4 and 5.5, straight and curved motions and the local solution set.

- [`tangent_verified`](ButsonChartsChallenge.lean#L935) The real and rational dephased dimensions are four and one. Four coordinates determine a real tangent vector, and a straight dephased phase motion is exactly a real multiple of the displayed binary direction.

- [`families_verified`](ButsonChartsChallenge.lean#L939) Two three-parameter analytic charts have distinct tangent hyperplanes spanning the real tangent. For any outer complex Hadamard matrix of positive order m, the first chart yields an immersed family with 3m parameters.

- [`tests_verified`](ButsonChartsChallenge.lean#L943) At the same seed the nonvanishing and companion tests hold. The discriminant along the specified transverse curve has derivative 34 + 24√2 at zero.

- [`local_model_verified`](ButsonChartsChallenge.lean#L947) Assuming the stated regular reconstruction implication, four analytic parameters describe every sufficiently close labelled dephased solution, with an analytic inverse on the image.

The tangent, chart, tensor extension and nondegeneracy calculations are unconditional. Only the local description of the entire dephased solution set takes the regular reconstruction implication as an input.

## Inputs

- B. R. Karlsson, [Three-parameter complex Hadamard matrices of order 6](https://doi.org/10.1016/j.laa.2010.08.020). Equation (2.4), Proposition 4 and Corollary 6 supply the block form used in two different row and column orders. The chart claims are proved in Lean.

- M. Cárdenes Wuttig, J. Tindall, [A complete classification of complex Hadamard matrices of order six](https://arxiv.org/abs/2608.18053v2). Definition 20, Theorem 21, equations (64)–(66) and (69), and Lemma S.7 motivate ButsonCharts.BHRamification.Reconstruction. That implication is an explicit premise of the last statement. The local tests are proved here.

## Reproduce the comparison

This selection uses the proofs in the version 1.0.0 supplement. The comparison files were prepared after publication. They complement the three selections shipped with the paper.

Keep the [proof library](../formal/README.md) beside this directory. Use the pinned Lean 4.37.1 toolchain. From this directory run `lake build` for the solution and `lake build ButsonChartsChallenge` for the statements.

The [Challenge](ButsonChartsChallenge.lean) defines the mathematical objects and leaves the selected propositions to be proved. The [Solution](ButsonChartsSolution.lean) imports the published proofs and a [separate copy of the definitions](ButsonChartsDefinitions.lean) in the same order as the Challenge. This keeps Lean’s auxiliary proof names consistent. Lean checks that the published proofs apply to those definitions. [Comparator](comparator.json) checks their agreement. The [metadata](formalization.yaml) identifies the scope, sources and review.

Benedek Blackthorn offers the original Lean code under [Apache-2.0](../LICENSE) or [MIT](../LICENSE-MIT).
