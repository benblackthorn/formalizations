# Integral complements of cyclic ternary Legendre words

Benedek Blackthorn · Version 1.1.0 · [Article](https://doi.org/10.5281/zenodo.25437271)

[Challenge.lean](Challenge.lean) states the four clauses of the reconstruction theorem, the inert-prime obstruction and three statements about the integer time norm. A word of length n lists the exponents of a primitive cube root of unity ω at the n sites of the cyclic group. The first five statements do not require normalization. A mate makes the two periodic autocorrelations add to −2 at every nonzero shift. An integral complement has coefficients in the Eisenstein integers ℤ[ω] and satisfies these equations together with the energy equation 2n at shift zero.

| Declaration in `Census.IntegralMates` | Conclusion |
| --- | --- |
| `uniformResidue` | If every coefficient of an integral complement is 1 modulo 1 − ω, the complement is a ternary mate. |
| `reflectedResidues` | At a length n ≡ 2 (mod 3), if the residues of an integral complement are invariant under a reflection j ↦ c − j, the complement or its negative is a ternary mate. |
| `reversingPower` | At a length n ≡ 2 (mod 3) with 3^d ≡ −1 (mod n) for some d > 0, every integral complement or its negative is a ternary mate. |
| `lengthFifty` | A ternary word of length 50 has a ternary mate if and only if it has an integral complement. |
| `inertPrimeAtFortySeven` | Let p ≡ 2 (mod 3) be prime and let z in ℤ[ω] modulo p² satisfy z^47 = 1, z times its conjugate equal to 1, and z^0 + z^1 + ⋯ + z^46 = 0. If 96 minus the norm of the word evaluated at z is divisible by p and nonzero modulo p², the length-47 word has no ternary mate. |

The fourth and fifth statements concern an arbitrary individual word. Concluding that a whole length is empty also requires the exhaustive search, whose scope is described in the census.

## Integer time norm

For Lemma 3.3 put n = 3m − 1 and assume the word B sums to −1. Subtract 1 from each letter and divide by 1 − ω to get a row U. Let τ conjugate the entries and let ρ reverse time. Products below are cyclic convolutions. Write J for the constant row of ones, Y = U τ(U) − mJ and H = U ρ(τ(U)) − 2mJ.

- `scalarIntegrality` identifies each coefficient of Y with a rational integer.
- `scalarComplement` gives H = 2m − V ρ(τ(V)) when V is the reduced row of a normalized mate. Here the term 2m is supported at the origin alone.
- `scalarTimeNorm` gives the sum m of Y and the identity Y ρ(Y) = H ρ(H) − 3m²(m−1)J. It also gives the identity after substituting the expression for H from the preceding statement.

## Proofs and examples

[Solution.lean](Solution.lean) imports [the proofs and examples](formal/IntegralMateResults.lean). The [proof of the first statement](formal/FactorRigidity.lean) also serves in the other reconstruction results. The first four statements are Theorem 5.5. The fifth is Lemma 3.2.

- The first three use the length-five word with exponents 0, 1, 2, 2, 1, with its own letters and their negatives as integral complements. Here 5 ≡ 2 (mod 3) and 3² ≡ −1 (mod 5).
- The equivalence is applied to a nonconstant length-50 word.
- The length-47 instance takes the word of the article's example with p = 281 and z = 10,300 + 1,104ω modulo 281². The residual is 51,704 = 184 · 281, so it is divisible by 281 and nonzero modulo 281².
- The normalized word with exponents 1 and 2 is its own mate. It gives concrete instances of the last three statements at length two.

## Checking the statements

Use Linux with Elan, Git and bubblewrap (`bwrap`) installed. Keep the local `formal/` directory in place and run the following commands from this directory.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The toolchain (Lean 4.36.0) and the Mathlib revision are pinned. `lake comparator` is part of Lake in this toolchain, so no other package is needed. It runs the build and export in a bubblewrap sandbox. The build reports one `sorry` warning for each of the eight statements in `Challenge.lean`, which holds the statements without proofs.

The comparator checks that the eight theorems imported by `Solution.lean`, and the definitions they use, state exactly what `Challenge.lean` states. It checks that the proofs use only `propext`, `Classical.choice` and `Quot.sound`, and replays them in Lean's kernel and in the independent nanoda kernel. It ends with `Your solution is okay!`.

The proof project is available under Apache 2.0 or MIT. The article and the computation archive have their own terms.
