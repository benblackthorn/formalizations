# Formalizations

Lean 4 formalizations of mathematical research papers by Benedek Blackthorn.

Each paper has its own directory with pinned Lean and Mathlib versions, statements, and proofs checked within Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Papers

| Project | Paper | Lean | Statements | Palomar |
| --- | --- | --- | --- | --- |
| [`hadamard-counting`](hadamard-counting/README.md) | *An upper bound of exp(O(n²/log n)) on the number of Hadamard matrices* (v1.1.0, [version DOI](https://doi.org/10.5281/zenodo.24952985) · [concept DOI](https://doi.org/10.5281/zenodo.24643016)) | `v4.36.0` | [Counting](hadamard-counting/Challenge.lean) · [Listing](hadamard-counting/ListingChallenge.lean) | [Counting v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000065&version=1) · [Listing v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000036&version=1) |
| [`cyclic-ternary-census`](cyclic-ternary-census/README.md) | *A census of cyclic ternary Legendre pairs through length 50 and at length 56* (v1.0.0, reserved DOI `10.5281/zenodo.24992746`) | `v4.36.0` | [Integral complements and the inert-prime obstruction](cyclic-ternary-census/palomar/Challenge.lean) | Unregistered |

## Building a project

With [elan](https://github.com/leanprover/elan) installed, enter a project folder to fetch its cached Mathlib oleans and build:

```sh
cd hadamard-counting
lake exe cache get
lake build
```

For the ternary census, follow the [project build and verification commands](cyclic-ternary-census/README.md).

## Licence

Both projects use the [Apache License 2.0](LICENSE). The cyclic ternary census sources are also available under the [MIT License](cyclic-ternary-census/LICENSE-MIT). Vendored third-party libraries keep their upstream licences and notices inside each project's `vendor/` directory.
