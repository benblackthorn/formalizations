# Proofs of the arithmetic obstructions

Benedek Blackthorn · *A census of cyclic ternary Legendre pairs through length 50 and at length 56*

At length 47, a congruence can rule out every mate of a word. At even lengths, the low bits of the lag equations can rule out every orientation of a fixed pair of antipodal columns. The following Lean declarations give the precise statements used in the article. For the exhaustive censuses themselves, see the census records in the source supplement.

| Declaration | Conclusion |
| --- | --- |
| `Census.TimeNorm.scalarTimeNorm` | For a word of length n = 3m − 1 and sum −1, the first-coordinate row of Y has sum m and the stated periodic autocorrelations. For a native pair with both row sums −1, those autocorrelations have the residual profile. |
| `Census.TimeNorm.scalarIntegrality` | Every coefficient of Y equals the corresponding integer in that row. |
| `Census.TimeNorm.scalarComplement` | For a normalized pair, subtracting 2m at every site of the reduced correlation of B gives the negative reduced correlation of A with 2m added at zero. |
| `Census.terminalCharacter` | One character over the field of 111,109 elements rejects the 36,524 relative orientations of the 794 listed pairings. |
| `Census.inertCriterion` | At length 47, let p ≡ 2 (mod 3) be prime. Suppose z in ℤ[ω] modulo p² has z^47 = 1, norm 1 and 1 + z + ⋯ + z^46 = 0. If the residual 96 − N(A(z)) of a word A is divisible by p and nonzero modulo p², then A has no ternary mate. |
| `Census.inertCatalogue` | The specified 1,125 length-47 words are distinct, and each has no mate among all ternary words. |
| `Census.fibreFifty` | No orientation of the first supplied parent of class 150 at length 50 gives a pair. |
| `Census.fibreFiftySix` | No orientation of the width-28 parent of the two words displayed at length 56 gives a pair. |
| `Census.permutationCongruence` | For any ternary word and any permutation, the correlation modulo three equals the number of sites. |
| `Census.fiftyResidues` | The forty listed length-50 pairs pass the native congruences exactly for the divisors of twelve. |
| `Census.quotientCharacters` | Every listed pair fails at all primitive powers of the specified character modulo 31 at length 50 or modulo 73 at 56. Every native pair must pass the test at the specified base character. |
| `Census.doubleWidthReduction` | If the equations hold at width h and 2h divides the length, lags 0 through floor(h/2) decide the full width-2h test. |
| `Census.quotientLagObstructions` | Lags 0, 1 and 2 at width ten reject all forty length-50 pairs, while any two miss one. At length 56 the four real-sector survivors have width-eight energy 52. A pair requires 100. |
| `Census.evenSingleExclusions` | Every one of the 79 different words in the length-50 modulo-four list and each of the eight real-sector words at 56 lacks any ternary mate. |
| `Census.TernaryFactor.factorReconstruction` | An integral complement with every coefficient 1 modulo 1 − ω is a ternary mate. At a length n ≡ 2 (mod 3), an integral complement is a ternary mate up to a common sign when its residues are invariant under a reflection, or when 3^d ≡ −1 (mod n) for some d > 0. At length 50 a word has a ternary mate exactly when it has an integral complement. |
| `Census.TernaryFactor.nonnative_eight` | A particular eight-site word has an integral complement and has no ternary mate. |
| `Census.SpectralBoundary.strictBound` | Every Fourier power of the last length-50 word in Proposition 5.4 is strictly below 102. |
| `Census.fiftyParityWitness` | The printed length-50 words have the prescribed contents and pass every proper fold and all native lags modulo two. They fail modulo four. |

The pair predicate uses the complex periodic correlation on the ordinary cyclic group. The permutation congruence applies to any finite set. The two even-length fibre results allow both words to change. In an antipodal column the two sites share one orientation bit. The hypotheses on the index maps in `AntipodalParity.native_reject` enforce this for each word. The entire census at each of the three lengths still uses exhaustive computation. At 47, the supplement checks the two quadratic norms and enumerates the 181 integer lattices for the remaining 34 words. The general scalar time-norm identity has a Lean proof. The finite lattice exclusions use integer arithmetic in the accompanying reader.

For the remaining length-50 word, `Census.SpectralBoundary.strictBound` proves that every complex character has Fourier power strictly below 102. Six cyclic squarings and Cauchy–Schwarz certify the bound. The alternating character still prevents an integral mate.

## Build and replay

Use a separate, writable copy of this directory. With Elan installed, run:

```sh
lake exe cache get
lake build
lake env leanchecker --fresh CensusExclusions
```

The project pins Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lake uses the pinned dependency manifest. The cache command fetches prebuilt Mathlib objects. Replay requests up to 56 GiB. It schedules jobs within the available budget and stops a job if its sampled memory use exceeds its limit. A direct Lake build runs separately.

The proofs use `propext`, `Classical.choice` and `Quot.sound`. The comparison project covers four reconstruction statements, the inert-prime criterion and three statements about the integer time norm. The first registration covered the reconstruction statements and the inert-prime criterion. The supplement grants the MIT licence for this Lean code. The public project also offers the code under Apache 2.0.

## Prepare the independent checkers

The [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0) includes `leanexport` 3.1.0 from Lean revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and [NanoDa 0.4.17](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27) from revision `4c544ed4099c8227f07d5de77ad1e69fb0740a27`. With Elan and Python 3.11 or later, run the following on Linux or macOS in a new directory outside the supplement. The replay uses the installed binaries and their relative runtime-library layout.

```sh
toolchain=leanprover/lean4:v4.36.0
elan toolchain install "$toolchain"
lean=$(ELAN_TOOLCHAIN="$toolchain" elan which lean)
export MATHPUB_LEAN_TOOLCHAIN="$(dirname "$(dirname "$lean")")"
export MATHPUB_LEAN_CHECKERS="$PWD/checker-kit"
kit="$MATHPUB_LEAN_CHECKERS"
mkdir -p "$kit/exporter" "$kit/nanoda" "$kit/lib/lean"
install -m 755 "$MATHPUB_LEAN_TOOLCHAIN/bin/leanexport" "$kit/exporter/lean4export"
install -m 755 "$MATHPUB_LEAN_TOOLCHAIN/bin/nanoda_bin" "$kit/nanoda/nanoda_bin"
case $(uname -s) in
    Linux) extension=so ;;
    Darwin) extension=dylib ;;
esac
for library in libInit_shared libleanshared libleanshared_1 libleanshared_2; do
    cp -L "$MATHPUB_LEAN_TOOLCHAIN/lib/lean/$library.$extension" "$kit/lib/lean/"
done
python3 - "$kit" "$toolchain" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

kit = Path(sys.argv[1])
executables = {}
for name, relative_path in (
    ("exporter", "exporter/lean4export"),
    ("nanoda", "nanoda/nanoda_bin"),
):
    binary = kit / relative_path
    with binary.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    executables[name] = {"bytes": binary.stat().st_size, "sha256": digest}
handoff = {
    "toolchain": sys.argv[2],
    "sources": {
        "lean4export": {"revision": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"},
        "nanoda": {"revision": "4c544ed4099c8227f07d5de77ad1e69fb0740a27"},
    },
    "executables": executables,
}
(kit / "tool-handoff.json").write_text(json.dumps(handoff, indent=2) + "\n")
PY
```

Keep these environment variables set when you return to the writable supplement copy. The supplement's main README gives the package and cache paths and the full replay commands.

## Sources

`TerminalWords.lean` gives the literal pairings. `TerminalFrequency.lean` verifies the small-field evaluations, and `TerminalCertificate.lean` proves the relative-clock exclusion.

`CensusDefinitions.lean` and `CensusStatements.lean` state the printed conditions. `MateNorm.lean` proves the Fourier identity and the inert-prime norm obstruction. `NativeCorrelation.lean` relates the integer coefficients to the complex lags. `CensusInert.lean` applies the norm obstruction to these lags at length 47. `NormCertificate.lean` and `CertifiedPrime.lean` prove that the finite tests imply nonexistence. `LucasPrimes*` certifies the primes, and `InertRows*` checks the character and residual for each word. `Length47.lean` assembles the rows. `CensusRoots.lean` identifies them with the printed catalogue and proves the ternary words distinct.

`BooleanParity.lean` and `SignObstruction.lean` prove the identities for the low bits of a signed sum. `EvenFrame.lean` derives the equations from the native lags. `NativeFibre.lean` proves that independent swaps exhaust all words with the given unordered columns. `FrameFifty.lean` and `FrameFiftySix.lean` give the two polynomial certificates, and `EvenExamples.lean` applies them.

`PermutationCongruence.lean` proves cancellation modulo three. `Length50Residues.lean` reduces the native congruences to the gcd of their integer coefficients. `QuotientCharacters.lean` checks the small-field tests and the proper-quotient example. Parent generation and the counts of orientations above the parent lists are computed by the separate readers in the source supplement.

`QuotientLagSymmetry.lean` proves the reduction to independent lags at twice a known width. `FoldEnergy.lean` proves the zero-lag compression identity for every homomorphism of finite abelian groups. `QuotientLagTests.lean` checks which of the ten compressed lags vanish on each length-50 pair and computes the four length-56 energies. `CensusExamples.lean` gives joint instances of the inert-prime criterion, the two antipodal fibre exclusions, width doubling, permutation congruence, and the scalar time-norm identity. The replay checks each instance against the theorem it applies.

`FactorRigidity.lean` proves the integral-complement theorem stated in `FactorStatement.lean`. `ScalarTimeNorm.lean` proves the identity in `ScalarTimeStatement.lean`. `EvenSingleRows.lean` treats the even-length word lists, and `SpectralBoundary.lean` bounds the Fourier powers of the exceptional word at length 50.

`CatalogueWords.lean` gives the length-47 single-word catalogue. `TerminalBlock1.lean` through `TerminalBlock4.lean` check disjoint parts of the pairing list. `TerminalChecks.lean` combines them and `TerminalStatement.lean` gives the statement for all orientations. `CensusExclusions.lean` imports the public results.
