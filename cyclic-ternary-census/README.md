# Integral complements of cyclic ternary Legendre words

Benedek Blackthorn · Companion to [*A census of cyclic ternary Legendre pairs through length 50 and at length 56*, version 1.1.0](https://doi.org/10.5281/zenodo.25437271).

An Eisenstein-integer complement satisfies the pair equations at every nonzero shift and the energy equation at zero. Theorem 5.5 recovers a ternary mate under conditions on the residues or the length. In particular, at length 50 a ternary word has a mate exactly when it has an integral complement. Lemma 3.2 gives an inert-prime test that can exclude every mate of one word at length 47.

The [first Palomar registration](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000028&version=1) covers those five statements at its [original commit](https://github.com/benblackthorn/formalizations/tree/2b65ec37034d704c99a80e1992bdfea35cb6968d/cyclic-ternary-census/palomar). This edition adds three statements from Lemma 3.3. They concern an integer row obtained by convolution and the autocorrelation it must have. The full censuses and the unrestricted exclusions at 47, 50 and 56 rely on exhaustive computation.

- [Eight statements](palomar/Challenge.lean)
- [Comparator and examples](palomar/PALOMAR.md)
- [Proof library](palomar/formal/README.md)

## Build and inspect

On Linux with Elan, Git and bubblewrap installed, start in this directory. The project pins Lean 4.36.0 and Mathlib.

```sh
cd palomar
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The Lean project is available under [Apache 2.0](LICENSE) or [MIT](LICENSE-MIT).
