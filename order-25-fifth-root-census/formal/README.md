# Enumeration and defect gaps for fifth-root Hadamard matrices of order 25 with a nonzero projective translation

Benedek Blackthorn, Independent researcher ([ORCID](https://orcid.org/0009-0004-3906-2919))

## Lean project

The modules starting with `Order25Profile` handle stabilizers and rank calculations. `Order25PrintedProfileCoverage` checks the union of the ten orbits. `Order25GapPair` modules give the spectral comparison. The adjacent `article` directory poses the twenty-five questions in `Order25ArticleChallenge.lean` and supplies the answers in `Order25ArticleAnswer.lean`. Registration of all twenty-five comparisons is delayed.

The entry module [`Order25PrintedEndpointsWithUnnumberedResults`](Order25PrintedEndpointsWithUnnumberedResults.lean) imports the results. The [component map](components.json) gives the full scope of each result and its proof declaration. The table pairs each statement with the declaration used to compare it with the proof.

| Article | Statement | Proof of the displayed statement |
| --- | --- | --- |
| Unit gains | `LegendrePairs.Order25.FifthCensus.printedUnitGainNormalizationClaim` | `LegendrePairs.Order25.FifthCensus.printedUnitGainNormalization` |
| Census | `LegendrePairs.Order25.FifthCensus.printedCensus` | `LegendrePairs.Order25.FifthCensus.Intersection.answer` |
| Normal form | `LegendrePairs.Order25.FifthCensus.ProfileData.normalClaim` | `LegendrePairs.Order25.FifthCensus.ProfileData.normal_form` |
| Full row kernel | `LegendrePairs.Order25.FifthCensus.ProjectiveRows.originalRowKernelFourierClaim` | `LegendrePairs.Order25.FifthCensus.ProjectiveRows.originalRowKernelFourier` |
| Equivalence | `LegendrePairs.Order25.FifthCensus.ProfileData.profileClaim` | `LegendrePairs.Order25.FifthCensus.ProfileData.profiles` |
| Fixed fibres | `LegendrePairs.Order25.FifthCensus.ProfileData.printedFixedFibreClaim` | `LegendrePairs.Order25.FifthCensus.ProfileData.printedFixedFibre` |
| Profile sizes | `LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster.printedProfileOrbitClaim` | `LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster.printedProfileOrbit` |
| Phase dimensions | `LegendrePairs.Order25.FifthCensus.ProfileData.printedPhaseClaim` | `LegendrePairs.Order25.FifthCensus.ProfileData.printedPhaseDimensions` |
| Ordinary classes | `LegendrePairs.Order25.FifthCensus.ProfileData.printedOrdinaryClaim` | `LegendrePairs.Order25.FifthCensus.ProfileData.printedOrdinaryClasses` |
| Real maxima | `LegendrePairs.Order25.FifthCensus.ProfileData.printedRealMaxClaim` | `LegendrePairs.Order25.FifthCensus.ProfileData.printedRealMaxima` |
| One-sided example | `LegendrePairs.Order25.FifthCensus.ProfileData.OneSided.printedOneSidedTranslationClaim` | `LegendrePairs.Order25.FifthCensus.ProfileData.OneSided.printedOneSidedTranslation` |
| Affine dimensions | `LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.printedCrossedPhysicalClaim` | `LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.printedCrossedPhysical` |
| Spectral comparison | `LegendrePairs.Order25.FifthCensus.Spectra.claim` | `LegendrePairs.Order25.FifthCensus.Spectra.answer` |
| Fixed-space transport | `LegendrePairs.Order25.FifthCensus.GapData.printedBerezinTransportClaim` | `LegendrePairs.Order25.FifthCensus.GapData.printedBerezinTransport` |
| Weighted transport | `LegendrePairs.Order25.FifthCensus.GapData.printedWeightedPassageClaim` | `LegendrePairs.Order25.FifthCensus.GapData.printedWeightedPassage` |
| Sparse spectrum | `LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum.printedPlainSpectrumClaim` | `LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum.printedPlainSpectrum` |
| Table orbits | `LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedOrbitSizeClaim` | `LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedOrbitSizes` |
| Table kernels | `LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedProjectiveKernelClaim` | `LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedProjectiveKernels` |
| Real defects | `LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedRealDefectClaim` | `LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedRealDefects` |
| Rational defects | `LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedRationalDefectClaim` | `LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedRationalDefects` |
| Spectral pages | `LegendrePairs.Order25.FifthCensus.GapData.printedPlainSpectralPageClaim` | `LegendrePairs.Order25.FifthCensus.GapData.printedPlainSpectralPageCount` |
| Off-Fourier bound | `LegendrePairs.Order25.FifthCensus.GapData.offFourierGap` | `LegendrePairs.Order25.FifthCensus.GapSolution.offFourierGap` |
| Rational floor | `LegendrePairs.Order25.FifthCensus.GapData.printedRowProfileRationalFloorClaim` | `LegendrePairs.Order25.FifthCensus.GapData.printedRowProfileRationalFloor` |
| Plain profile bound | `LegendrePairs.Order25.FifthCensus.GapData.printedPlainOffFourierBoundClaim` | `LegendrePairs.Order25.FifthCensus.GapData.printedPlainOffFourierBound` |
| Factored spectrum | `LegendrePairs.Order25.FifthCensus.GapData.printedExceptionalSpectrumClaim` | `LegendrePairs.Order25.FifthCensus.GapData.printedExceptionalSpectrum` |

## Checking the reductions

For the class counts in Section 2, the `Order25FourMass` lemmas recombine both arms and the intersection. The proof of `census_with_converse` in `Order25FifthIntersectionSolution` gives the seven totals. For the independent calculation of the row total from ten fibres, see `row_card_from_printed_fibres` in `Order25PrintedFibreCountCompatibility`. The modules on fixed counts and turns check the involution and its fixed set separately. The orbit size alone does not determine that set. The two tests in `Order25PrintedOrdinaryControls` distinguish a nonempty fibre from an identification of different orbits.

For the phase quotient, the coordinate and quotient maps in `Order25ProfilePhaseQuotient` test the passage from a page to its class. The fixed-fibre control shows why counting cycles before projection can fail. The original projective-kernel modules check the anchor and divisibility on actual columns and rows. The direction, palette, flatness, comparison and Fourier-kernel tests distinguish a unique translation direction from the full kernel. The general criterion is in `Order25OverlapClasses`. For the one-sided example and the effect of transposition, see `Order25PrintedOneSidedSolution` and `Order25PrintedOneSidedControls`.

For the ten profiles, check the lexicographic decoding, the first pivot and the sixteen ranks in the `Order25Profile00001Ticket` files against their histogram. The control for profile 00124 substitutes profile 00123 and detects a mismatch at row 22, column 19 after the first pivot. The raw table checks its span before taking the quotient. In the transpose calculation the `Order25Orbit` tests compare the word relation, affine actions, axis changes and fixed ranks. The `Order25Labels` and crossed-coordinate tests read the two placements back as matrices. In a cycle of length one, use `scalarCycleSum_at_fixed` to check the value used in that comparison.

For Section 3, the primary cycle controls count both arms and detect an omitted closing edge. The plain spectrum and Table 2 controls test deletion of a cubic term, a wrong affine word and the projective anchor. The `Order25GapPair` tests check the original Gram and shift hypotheses, normalization, double transposition, the four embeddings and the conversion of physical ranks into rational dimensions. Compare the ranks on the same matrix before and after normalization. To bound the gap by 80 the Lean proof already uses the bound of 48 for the other characteristic polynomials, via `not_fourier` in `Order25SpectrumMaximum`.

## Build

Use Lean 4.37.1 and the Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` recorded in [the lock file](lake-manifest.json). From this directory, in a separate working copy, run

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake --no-cache --keep-toolchain build Order25Protected
```

Use a machine with enough memory for Mathlib. Limit concurrent processes at the operating-system level. A successful build produces the object files for the requested target. The separate kernel checks permit only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone gives no independent kernel verdict or registry comparison.

## Licence

Benedek Blackthorn offers this Lean project under the MIT licence or the Apache License, Version 2.0. Its dependencies retain their own terms.
