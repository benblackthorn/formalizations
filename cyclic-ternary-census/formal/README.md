# Proofs of the arithmetic obstructions

Benedek Blackthorn · Version 1.0.0 · *A census of cyclic ternary Legendre pairs through length 50 and at length 56*

9 December 2026 · [DOI 10.5281/zenodo.24992746](https://doi.org/10.5281/zenodo.24992746)

At length 47, a congruence can rule out every mate of a word. At even lengths, the low bits of the lag equations can rule out every orientation of a fixed pair of antipodal columns. The following Lean declarations give the precise statements used in the article. For the exhaustive censuses themselves, see the census records in the source supplement.

| Declaration | Conclusion |
| --- | --- |
| `Census.TimeNorm.scalarTimeNorm` | At any length n = 3m − 1, a normalized word gives an integer row of sum m. A mate prescribes its entire periodic autocorrelation. |
| `Census.terminalCharacter` | One character over the field of 111,109 elements rejects the 36,524 relative orientations of the 794 listed pairings. |
| `Census.inertCriterion` | At length 47, let p ≡ 2 (mod 3) be prime. Suppose z in ℤ[ω] modulo p² has z^47 = 1, norm 1 and 1 + z + ⋯ + z^46 = 0. If the residual 96 − N(A(z)) of a word A is divisible by p and nonzero modulo p², then A has no ternary mate. |
| `Census.inertCatalogue` | The specified 1,125 length-47 words are distinct, and each has no mate among all ternary words. |
| `Census.fibreFifty` | No orientation of the first supplied parent of class 150 at length 50 gives a pair. |
| `Census.fibreFiftySix` | No orientation of the width-28 parent of the two words displayed at length 56 gives a pair. |
| `Census.permutationCongruence` | For any ternary word and any permutation, the correlation modulo three equals the number of sites. |
| `Census.fiftyResidues` | The forty listed length-50 pairs pass the native congruences exactly for the divisors of twelve. |
| `Census.quotientCharacters` | Every listed pair fails at all primitive powers of the specified character modulo 31 at length 50 or modulo 73 at 56. Every pair passes the corresponding character test. |
| `Census.doubleWidthReduction` | If the equations hold at width h and 2h divides the length, lags 0 through floor(h/2) decide the full width-2h test. |
| `Census.quotientLagObstructions` | Lags 0, 1 and 2 at width ten reject all forty length-50 pairs, while any two miss one. At length 56 the four real-sector survivors have width-eight energy 52. A pair requires 100. |
| `Census.evenSingleExclusions` | Every one of the 79 different words in the length-50 modulo-four list and each of the eight real-sector words at 56 lacks any ternary mate. |
| `Census.TernaryFactor.factorReconstruction` | An integral complement with every coefficient 1 modulo 1 − ω is a ternary mate. At a length n ≡ 2 (mod 3), an integral complement is a ternary mate up to a common sign when its residues are invariant under a reflection, or when 3^d ≡ −1 (mod n) for some d > 0. At length 50 a word has a ternary mate exactly when it has an integral complement. |
| `Census.TernaryFactor.nonnative_eight` | A particular eight-site word has an integral complement and has no ternary mate. |
| `Census.SpectralBoundary.strictBound` | Every Fourier power of the last length-50 word in Proposition 5.4 is strictly below 102. |
| `Census.fiftyParityWitness` | The printed length-50 words have the prescribed contents and pass every proper fold and all native lags modulo two. They fail modulo four. |

The pair predicate uses the complex periodic correlation on the ordinary cyclic group. The permutation congruence applies to any finite set. The two even-length results allow both words to change. The entire census at each of the three lengths still uses exhaustive computation. At 47, the supplement checks the two quadratic norms and enumerates the 181 integer lattices for the remaining 34 words. The general scalar time-norm identity has a Lean proof. The finite lattice exclusions use integer arithmetic in the accompanying reader.

For the remaining length-50 word, `Census.SpectralBoundary.strictBound` proves that every complex character has Fourier power strictly below 102. Six cyclic squarings and Cauchy–Schwarz certify the bound. The alternating character still prevents an integral mate.

## Build and replay

Use a separate, writable copy of this directory. With Elan installed, run:

```sh
lake exe cache get
lake build
lake env leanchecker --fresh CensusExclusions
```

The project pins Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lake uses the pinned dependency manifest. The cache command fetches prebuilt Mathlib objects. The full replay profile requests 56 GiB on a large workstation. The replay program reduces its memory allowance and worker count on smaller machines.

The proofs use `propext`, `Classical.choice` and `Quot.sound`. The separate five-statement Palomar project uses `Challenge.lean` for the statements and `Solution.lean` for the proofs of the integral-complement and inert-prime results. The Lean sources and project configuration are available under [Apache-2.0](../LICENSE) or [MIT](../LICENSE-MIT).

## Sources

`TerminalWords.lean` gives the literal pairings. `TerminalFrequency.lean` verifies the small-field evaluations, and `TerminalCertificate.lean` proves the relative-clock exclusion.

`CensusDefinitions.lean` and `CensusStatements.lean` state the printed conditions. `MateNorm.lean` proves the Fourier identity and the inert-prime norm obstruction. `NativeCorrelation.lean` relates the integer coefficients to the complex lags. `NormCertificate.lean` and `CertifiedPrime.lean` prove that the finite tests imply nonexistence. `LucasPrimes*` certifies the primes, and `InertRows*` checks the character and residual for each word. `Length47.lean` assembles the rows. `CensusRoots.lean` identifies them with the printed catalogue and proves the ternary words distinct.

`BooleanParity.lean` and `SignObstruction.lean` prove the identities for the low bits of a signed sum. `EvenFrame.lean` derives the equations from the native lags. `NativeFibre.lean` proves that independent swaps exhaust all words with the given unordered columns. `FrameFifty.lean` and `FrameFiftySix.lean` give the two polynomial certificates, and `EvenExamples.lean` applies them.

`PermutationCongruence.lean` proves cancellation modulo three. `Length50Residues.lean` reduces the native congruences to the gcd of their integer coefficients. `QuotientCharacters.lean` checks the small-field tests and the proper-quotient example. Parent generation and the counts of orientations above the parent lists are computed by the separate readers in the source supplement.

`QuotientLagSymmetry.lean` proves the reduction to independent lags at twice a known width. `FoldEnergy.lean` proves the compression identity for every homomorphism of finite abelian groups. `QuotientLagTests.lean` checks which of the ten compressed lags vanish on each length-50 pair and computes the four length-56 energies. `CensusExamples.lean` applies these and the other stated obstructions to explicit words.

`FactorRigidity.lean` proves the integral-complement theorem stated in `FactorStatement.lean`. `ScalarTimeNorm.lean` proves the identity in `ScalarTimeStatement.lean`. `EvenSingleRows.lean` treats the even-length word lists, and `SpectralBoundary.lean` bounds the Fourier powers of the exceptional word at length 50.

`CatalogueWords.lean` gives the length-47 single-word catalogue. `TerminalBlock1.lean` through `TerminalBlock4.lean` check disjoint parts of the pairing list. `TerminalChecks.lean` combines them and `TerminalStatement.lean` gives the statement for all orientations. `CensusExclusions.lean` imports the public results.
