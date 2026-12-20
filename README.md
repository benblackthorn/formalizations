# Formalizations

Lean 4 formalizations of mathematical research papers by Benedek Blackthorn.

Each paper has its own directory with pinned Lean and Mathlib versions, statements, and proofs checked within Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Papers

| Project | Paper | Lean | Statements | Palomar |
| --- | --- | --- | --- | --- |
| [`hadamard-counting`](hadamard-counting/README.md) | *An upper bound of exp(O(n²/log n)) on the number of Hadamard matrices* (v1.1.0, [version DOI](https://doi.org/10.5281/zenodo.24952985) · [concept DOI](https://doi.org/10.5281/zenodo.24643016)) | `v4.36.0` | [Counting](hadamard-counting/Challenge.lean) · [Listing](hadamard-counting/ListingChallenge.lean) | [Counting v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000065&version=1) · [Listing v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000036&version=1) |
| [`cyclic-ternary-census`](cyclic-ternary-census/README.md) | *A census of cyclic ternary Legendre pairs through length 50 and at length 56* (v1.1.0, [Zenodo](https://doi.org/10.5281/zenodo.25437271)) | `v4.36.0` | [Integral complements, inert primes and time norms](cyclic-ternary-census/palomar/Challenge.lean) | [First five statements, v1.0.0](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000028&version=1) |
| [`approximate-duality`](approximate-duality/README.md) | *Approximate Duality from the Entropy of Linear Combinations* (v1.0.0, [Zenodo](https://doi.org/10.5281/zenodo.25267421) · [Hexagon](https://hexagonmath.org/2612.03597v1)) | `v4.37.1` | [58 statements](approximate-duality/Challenge.lean) | Unregistered |
| [`polynomial-sumset-extractors`](polynomial-sumset-extractors/README.md) | *Sharp Entropy Bounds for Polynomial Sumset Extractors* (v1.0.1, [Zenodo](https://doi.org/10.5281/zenodo.25362291) · [Hexagon v1.0.0](https://hexagonmath.org/2612.03624v1)) | `v4.37.1` | [63 statements](polynomial-sumset-extractors/PSChallenge.lean) | Unregistered |
| [`prime-cycle-conductor-descent`](prime-cycle-conductor-descent/README.md) | *Conductor descent and exact exclusions for Legendre pairs* (v1.0.0, [Zenodo](https://doi.org/10.5281/zenodo.25343839)) | `v4.37.1` | [89 statements in 19 comparisons](prime-cycle-conductor-descent/formal/README.md#comparison-statements) | Unregistered |
| [`inner-product-probabilistic-rank`](inner-product-probabilistic-rank/README.md) | *Inner Product against Low Probabilistic Rank* (v1.0.0, [Zenodo](https://doi.org/10.5281/zenodo.25391976)) | `v4.37.1` | [33 statements](inner-product-probabilistic-rank/WChallenge.lean) | Unregistered |

## Building a project

With [elan](https://github.com/leanprover/elan) installed, enter a project folder to fetch its cached Mathlib oleans and build:

```sh
cd hadamard-counting
lake exe cache get
lake build
```

The [ternary census](cyclic-ternary-census/README.md), [Approximate Duality](approximate-duality/README.md#build-and-inspect), [Sharp Entropy](polynomial-sumset-extractors/README.md#build-and-inspect) and [Inner Product](inner-product-probabilistic-rank/README.md#build-and-inspect) have their own build instructions. The [Sharp Entropy v1.0.0 supplement](polynomial-sumset-extractors/README.md#building-the-zenodo-supplement) needs a Git URL update to find the same pinned proof here.

For [conductor descent](prime-cycle-conductor-descent/formal/README.md#build), run the build in `prime-cycle-conductor-descent/formal/` with Lean and Mathlib 4.37.1.

## Licence

All projects use the [Apache License 2.0](LICENSE). The [cyclic ternary census](cyclic-ternary-census/LICENSE-MIT), [Approximate Duality](approximate-duality/LICENSE-MIT) and [Sharp Entropy](polynomial-sumset-extractors/LICENSE-MIT) sources are also available under the MIT License. The [conductor descent notices](prime-cycle-conductor-descent/README.md#rights-and-notices) explain the same choice for the author's code and the terms for documentation and third-party data. For [Inner Product](inner-product-probabilistic-rank/README.md#credit-and-licence), the [MIT option](inner-product-probabilistic-rank/LICENSE-MIT) applies only to the original work. The [OpenAI sources and their adaptations](inner-product-probabilistic-rank/PROVENANCE.md) use Apache-2.0. Vendored third-party libraries keep their upstream licences and notices inside each project's `vendor/` directory.
