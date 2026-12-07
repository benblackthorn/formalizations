# Formalizations

Lean 4 formalizations of mathematical research papers by Benedek Blackthorn.

Each top-level folder is a self-contained Lake project with pinned Lean and Mathlib toolchains, proof-free statement files importing only Mathlib, and proofs checked within Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Papers

| Project | Paper | Lean | Statements |
| --- | --- | --- | --- |
| [`hadamard-counting`](hadamard-counting/README.md) | *An upper bound of exp(O(n²/log n)) on the number of Hadamard matrices* (v1.1.0, [DOI](https://doi.org/10.5281/zenodo.24952985)) | `v4.36.0` | [Counting](hadamard-counting/Challenge.lean) · [Listing](hadamard-counting/ListingChallenge.lean) |

## Building a project

With [elan](https://github.com/leanprover/elan) installed, enter a project folder to fetch its cached Mathlib oleans and build:

```sh
cd hadamard-counting
lake exe cache get
lake build
```

## Licence

Original Lean sources are released under the [Apache License 2.0](LICENSE). Vendored third-party libraries keep their upstream licences and notices inside each project's `vendor/` directory.
