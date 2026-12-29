# Permutation blocks and the growth of Butson defect gaps

For an odd prime p, changing one permutation in a matrix of order p² gives equal real and rational defects exactly for affine permutations. The largest gap in this family and the gap for one transposition are each asymptotic to p³. For every exact level q outside 1, 2, 3, 4 and 6, a single swap seed has a positive limiting gap divided by the square of the order along its tensor powers.

One can change the permutation to enlarge the gap at a given prime. At seven a three-cycle beats a transposition. The asymptotic bound shows that this improvement does not affect the leading constant. The final result tracks one matrix for each allowed level through all its ordinary tensor powers.

## Setting

A complex Hadamard matrix is a square matrix with entries of modulus one and pairwise orthogonal rows. Give each entry its own phase velocity and linearize the row orthogonality equations. The real defect is the dimension of their real solution space. The rational defect is the dimension over the rationals of the solutions with rational coordinates. Fixing one row and one column gives the dephased versions. The gap is the real defect minus the rational defect.

An affine permutation of the prime field has the form x ↦ ax + b with a nonzero. The gap is unchanged when the common row and column phase directions are removed. The limits over primes and the limit over tensor powers use different parameters. For the latter the seed, the alphabet and the primitive root stay fixed.

## What the comparison checks

[Rational and real defects of Butson Hadamard matrices at a fixed level](https://doi.org/10.5281/zenodo.25658080), version 1.0.0. Sections 6.1 to 6.3, including the inversion example, amplification, the swap seed and the prime Fourier product.

- [`physical_ranks`](ButsonPermutationsChallenge.lean#L926) For a permutation of a prime field in block zero the displayed matrix satisfies the Gram and alphabet conditions. The two permutation counts give its full dimensions, and subtracting row and column phases gives the dephased dimensions.

- [`rigidity_verified`](ButsonPermutationsChallenge.lean#L930) For odd p, a common quadratic character on the secant slopes forces an affine permutation. The two total counts agree exactly for affine permutations.

- [`examples_verified`](ButsonPermutationsChallenge.lean#L934) The calculated local and total counts specialize to inversion fixing zero and to a transposition, with the dephasing conventions in the examples.

- [`estimates_verified`](ButsonPermutationsChallenge.lean#L938) For odd primes the largest gap is at most p(p−1)(p−2). Both it and the transposition gap are asymptotic to p³. At seven the displayed three-cycle has gap 108, versus 90 for the swap.

- [`borders_verified`](ButsonPermutationsChallenge.lean#L942) The order-ten inversion example and its products with Walsh matrices of order 2^r have exact level ten. The product gap is at least 5 times 2^r.

- [`prime_product`](ButsonPermutationsChallenge.lean#L946) For a prime p, arbitrary block permutations and r at least zero, write M = p^r. Tensoring the seed with the elementary abelian Fourier matrix replaces each full defect d by M²d − p(p−1)(M²−M).

- [`amplification_verified`](ButsonPermutationsChallenge.lean#L950) For two complex Hadamard matrices the product gap dominates the sum of each gap weighted by the other rational defect. Iteration gives the stated lower bound on every tensor power.

- [`swap_density`](ButsonPermutationsChallenge.lean#L954) At positive q outside 1, 2, 3, 4 and 6, the block-zero swap has exact level q and gap at least φ(q)(φ(q)−3). Along its ordinary powers the gap divided by the square of the order tends to 1/|C| − 1/|G|, with C proper in the finite group G.

The odd-prime comparison treats one exceptional permutation. The Fourier product allows arbitrary block permutations at every prime. The fixed swap construction works at every positive integer level outside 1, 2, 3, 4 and 6.

## Reproduce the comparison

This selection uses the proofs in the version 1.0.0 supplement. The comparison files were prepared after publication. They complement the three selections shipped with the paper.

Keep the [proof library](../formal/README.md) beside this directory. Use the pinned Lean 4.37.1 toolchain. From this directory run `lake build` for the solution and `lake build ButsonPermutationsChallenge` for the statements.

The [Challenge](ButsonPermutationsChallenge.lean) defines the mathematical objects and leaves the selected propositions to be proved. The [Solution](ButsonPermutationsSolution.lean) imports the published proofs and a [separate copy of the definitions](ButsonPermutationsDefinitions.lean) in the same order as the Challenge. This keeps Lean’s auxiliary proof names consistent. Lean checks that the published proofs apply to those definitions. [Comparator](comparator.json) checks their agreement. The [metadata](formalization.yaml) identifies the scope, sources and review.

Benedek Blackthorn offers the original Lean code under [Apache-2.0](../LICENSE) or [MIT](../LICENSE-MIT).
