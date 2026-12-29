# Finite Fourier fibres and a circuit correction to the length

For a finite abelian group, the ideal Fourier profile has only finitely many reciprocal solutions up to scaling. A second theorem for complex hyperplane arrangements counts how much the critical scheme shortens when certain circuits have zero total weight.

This project covers Theorems 2.1 and 4.1 of [Finite reciprocal Fourier fibres and the cyclic 14- and 22-root schemes](https://doi.org/10.5281/zenodo.25665597).

Ideal rows have off-peak correlation −1. Unit rows are counted up to phase and complex solutions up to scalar. For a constant off-peak value −r the hypotheses are r > 0 and (n−1)r ≤ n. At equality the principal Fourier power vanishes. The arrangement theorem applies to finite spanning families of nonzero complex linear forms with distinct kernels and nonzero weights of total zero.

## Statements

### `ReciprocalArrangements.finiteFourierProfiles`

Theorem 2.1. The ideal and constant negative profiles in this range have finite reciprocal fibres. For group order n > 1 the ideal length equals the beta invariant and is at most binom(2n−2,n−1). Cyclic groups of prime order attain equality.

### `ReciprocalArrangements.circuitLength`

Theorem 4.1. Suppose each nonempty proper balanced connected flat of the weighted arrangement above is a corank-one circuit with nonzero normal term. The critical scheme is finite. Its length equals the signed ordinary Euler characteristic of the projective complement minus the number of these labelled flats.

At two sites the ideal length is two. The example also checks a strictly positive principal power and a zero principal power. A second example uses five weighted planes and exactly one balanced circuit.

## Build

Keep this directory beside the complete `formal` directory. Run `lake build` here with the pinned toolchain. The default targets build the Solution and its examples. The separate Challenge gives the statements with proof placeholders. The Solution imports the library proofs and applies them to the displayed definitions. The Comparator configuration names the two results.

The author offers this Lean project under the Apache License, Version 2.0 and under the MIT licence. Its dependencies retain their own terms.
