# Scheme lengths for cyclic 14-roots and cyclic 22-roots

The complex schemes of labelled product-one cyclic 14-roots and 22-roots have lengths 8,464,344 and 495,304,294,056. At 22 the generic degree exceeds the length by 3,968,800, one for each nonempty proper balanced connected flat.

This project covers Theorem 5.1 and the divisibility argument following the theorem of [Finite reciprocal Fourier fibres and the cyclic 14- and 22-root schemes](https://doi.org/10.5281/zenodo.25665597).

The scheme lengths count multiplicity. At 22 the generic degree on the space of balanced weights is 495,308,262,856. The specified pencil adds −43t to the weight at coordinate zero and t to each other weight. For each counted flat there is a limiting point. For sufficiently small nonzero t there is a unique nearby critical point of local length one in the chosen chart, tending to that limit. At 14 the divisibility statement counts distinct solutions, with no assumption of reducedness.

## Statements

### `CyclicLengths.T51.schemeLengths`

Theorem 5.1. The two scheme lengths, the generic degree at 22 and the contribution of each labelled flat along the specified pencil.

### `CyclicLengths.T51.distinctCount`

Section 5. A complete finite list of distinct cyclic 14-roots has size divisible by 14. It cannot have size 8,464,307.

The examples compute the length difference and apply divisibility to an existing finite set of all solutions. This project includes the long exact rank calculation at 22. Limit concurrency and memory before starting a build.

## Build

Keep this directory beside the complete `formal` directory. Run `lake build` here with the pinned toolchain. The default targets build the Solution and its examples. The separate Challenge gives the statements with proof placeholders. The Solution imports the library proofs and applies them to the displayed definitions. The Comparator configuration names the two results.

The author offers this Lean project under the Apache License, Version 2.0 and under the MIT licence. Its dependencies retain their own terms.
