# Integral complements of cyclic ternary words

[Challenge.lean](Challenge.lean) states the four clauses of the reconstruction theorem and the inert-prime obstruction lemma. A word of length n lists the exponents of a primitive cube root of unity ω at the n sites of the cyclic group; no word is assumed normalized. A mate makes the two periodic autocorrelations add to −2 at every nonzero shift. An integral complement has coefficients in the Eisenstein integers ℤ[ω] and satisfies these equations together with the energy equation 2n at shift zero.

| Declaration in `Census.IntegralMates` | Conclusion |
| --- | --- |
| `uniformResidue` | If every coefficient of an integral complement is 1 modulo 1 − ω, the complement is a ternary mate. |
| `reflectedResidues` | At a length n ≡ 2 (mod 3), if the residues of an integral complement are invariant under a reflection j ↦ c − j, the complement or its negative is a ternary mate. |
| `reversingPower` | At a length n ≡ 2 (mod 3) with 3^d ≡ −1 (mod n) for some d > 0, every integral complement or its negative is a ternary mate. |
| `lengthFifty` | A ternary word of length 50 has a ternary mate if and only if it has an integral complement. |
| `inertPrimeAtFortySeven` | Let p ≡ 2 (mod 3) be prime and let z in ℤ[ω] modulo p² satisfy z^47 = 1, z times its conjugate equal to 1, and z^0 + z^1 + ⋯ + z^46 = 0. If 96 minus the norm of the word evaluated at z is divisible by p and nonzero modulo p², the length-47 word has no ternary mate. |

The last two statements concern an arbitrary individual word. Concluding that a whole length is empty also requires the exhaustive search, whose scope is described in the census.

[Solution.lean](Solution.lean) proves the five statements from the paper's [Lean sources](../formal/) and checks a concrete instance of the hypotheses of each.

- The first three use the length-five word with exponents 0, 1, 2, 2, 1, with its own letters and their negatives as integral complements; 5 ≡ 2 (mod 3) and 3² ≡ −1 (mod 5).
- The equivalence is applied to a nonconstant length-50 word.
- The length-47 instance takes the word of the article's example with p = 281 and z = 10,300 + 1,104ω modulo 281². The residual is 51,704 = 184 · 281, so it is divisible by 281 and nonzero modulo 281².

## Checking the statements

Use Linux with Elan, Git and bubblewrap (`bwrap`) installed. Keep the sibling `formal/` directory in place and run these commands from this directory:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The toolchain (Lean 4.36.0) and the Mathlib revision are pinned. `lake comparator` is part of Lake in this toolchain, so no other package is needed. It runs the build and export in a bubblewrap sandbox. The build reports one `sorry` warning for each of the five statements in `Challenge.lean`, which holds the statements without proofs.

The comparator checks that the five theorems of `Solution.lean`, and the definitions they use, state exactly what `Challenge.lean` states. It checks that the proofs use only `propext`, `Classical.choice` and `Quot.sound`, and replays them in Lean's kernel and in the independent nanoda kernel. It ends with `Your solution is okay!`.
