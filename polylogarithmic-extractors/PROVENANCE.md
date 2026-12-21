# Proof sources

Benedek Blackthorn wrote the original papers. The PE modules formalize this paper. The AD modules supply the repeated-sum estimate used in the partition argument. Both sets of files are available under either Apache-2.0 or MIT. See [LICENSE](LICENSE) and [LICENSE-MIT](LICENSE-MIT).

## Approximate duality

The source is [Approximate Duality, commit 18bf05d](https://github.com/benblackthorn/formalizations/tree/18bf05d67bf53618e6c2edfc1be082572a51fade/approximate-duality), by Benedek Blackthorn. We compile the portion needed for the repeated-list estimate in ADResults with Lean 4.37.1 and the Mathlib and PFR revisions in lake-manifest.json. The original project used Lean 4.37.0.

Nine of the 37 files match the originals byte for byte. The others identify their source in the header. We omit the applications to matching vectors and matrix lifts and the reduction to binary rectangles. The table records the changes against the linked revision, including comments, import changes and blank lines.

| Module | Original lines changed or removed | Lines added or revised here |
| --- | --- | --- |
| ADBinary | 4, 6–9, 15–139, 147–154, 161–184, 186–218 | 3–4, 7 |
| ADBlocks | 4, 8–9, 38, 44, 51, 79–86, 299, 301–304, 308, 316, 326, 341, 442, 481, 499, 521 | 3–4, 9, 38, 44, 51, 291, 293–296, 300, 308, 318, 333, 434, 473, 491, 513 |
| ADCharacters | 3–4, 241–248, 304, 393, 528–557, 560–566, 579–582, 587–652 | 3–7, 299, 388, 525 |
| ADCost | 76–80 | 3–4, 6–7 |
| ADDeficit | 3–6, 28 | 3–9, 31 |
| ADFibres | 4 | 3–4 |
| ADImage | 3–4, 7, 24–31, 35–36, 41, 49, 53, 56, 78, 86–102, 106–122 | 3–4, 7, 24, 28–29, 34, 42, 46, 49, 71, 79–80 |
| ADIndep | 3–4, 23–24, 31, 38–39, 42, 46, 90, 118 | 3–4, 7–8, 25–26, 33, 40–41, 44, 48, 92, 120 |
| ADLog | 78–85 | 2–3 |
| ADMarton | 38, 43, 52, 55, 63, 67, 74–75, 77, 125–126 | 2–3, 40, 45–46, 55, 58, 66, 70, 77–78, 127–128 |
| ADMixLower | 29–33 | 2–3, 26–75, 81 |
| ADNoise | 35–37, 75, 101, 166, 235, 237–244, 257–262, 273, 299, 418–426, 431, 466–469, 552–572, 1063, 1100, 1201, 1437 | 2–3, 7, 38–42, 80, 106, 171, 240, 254–255, 266, 292, 415, 1022, 1059, 1160, 1396 |
| ADPiece | 81–207 | 3–4, 6 |
| ADProduct | 80–93, 112, 114, 120–121, 123, 187, 196, 198, 222, 237, 240, 252, 264, 352–357, 360, 363–372, 397–411, 443–451 | 3–4, 6, 101, 103, 109–110, 112, 176, 185, 187, 211, 226, 229, 241, 253, 343 |
| ADProjection | 25, 28–30, 37, 55–57, 59, 72–81, 88 | 2–3, 27, 30–32, 39, 57–59, 61, 74–76, 83 |
| ADRelative | 3–4, 35, 67, 110, 114, 179 | 3–8, 39, 71, 114, 118, 183 |
| ADRestrict | 3–4, 54, 61 | 3–4, 6, 55, 62 |
| ADResults | 3–5, 7–13, 15–16, 23–49, 54–97 | 3–4, 6–10, 12 |
| ADReturn | 3–4, 13–24, 70–78, 81–86, 90–98, 102–120, 129–186, 336–341, 377, 380, 393, 395, 423–425, 428, 431, 435, 472–475, 477–479, 484, 512–514, 516–517, 532, 535, 537, 541–623, 843–969 | 3–6, 15–19, 67–68, 72–73, 77–78, 271, 274, 287, 289, 317–319, 322, 325, 329, 366–369, 371–373, 378, 406–408, 410–411, 426, 429, 431 |
| ADSelect | 3 | 3–4, 6–7 |
| ADSlope | 3–4, 20–27, 30, 34, 42 | 3–5, 23, 27, 35 |
| ADSpectrum | 3–6, 38 | 3–9, 41 |
| ADSpread | 4, 6, 59–108 | 3–4, 6–7, 9 |
| ADTensor | 3, 6, 33–40, 63 | 3–4, 7–8, 57 |
| ADTilt | 170 | 3–4, 6, 173 |
| ADTuple | 14–24, 53, 56, 65, 67, 72–74, 78–79, 89, 91, 115, 118, 134–135, 140, 161, 163, 165 | 2–3, 44, 47, 56, 58, 63–65, 69–70, 80, 82, 106, 109, 125–126, 131, 152, 154, 156 |
| ADTupleStep | 3–5, 34–35, 42–47, 51, 62–70, 75–178, 182–197, 200–201, 205, 207, 234, 244–246, 248, 250, 263, 273–274, 298–299, 328–461, 467–469, 487–491, 494, 496–555, 559–560, 563, 567–627, 636, 638–736, 958–959, 988, 991–992, 1011, 1026, 1029, 1036, 1068, 1118–1119, 1121, 1124–1125, 1130–1131, 1141, 1143, 1147, 1149, 1159–1160, 1162–1163, 1166, 1192, 1194, 1202, 1204, 1215, 1244, 1251, 1289, 1294, 1298, 1304, 1313, 1315, 1327 | 3–4, 6–7, 34–38, 40–42, 52, 63–64, 69–70, 76–79, 83, 85, 112, 122–124, 126, 128, 141, 151–152, 176, 229, 231, 237, 249, 251–254, 476–477, 506, 509–510, 529, 544, 547, 554, 586, 636–637, 639, 642–643, 648–649, 659, 661, 665, 667, 677–678, 680–681, 684, 710, 712, 720, 722, 733, 762, 769, 807, 812–813, 817, 823, 832, 834, 846 |
| ApproximateDuality | 4–5, 80–97, 105–153, 173, 175–1087, 1139–1318 | 3–4, 106, 108–111 |

### Shared arguments

* [ADMixLower](ADMixLower.lean) now supplies equality of laws, their product and image, summation against the image law and the formula for a sum with one summand. ADProduct uses the product law. ADTensor and ADProjection use equality of laws. The projection, restriction, deficit and spectrum estimates use `Law.map`. ADTilt and ADRelative use the single-summand formula that replaces the separate versions in ADBlocks and ADSpread.
* [ADNoise](ADNoise.lean) uses the tuple definition of entropy. The identity `ent_eq_atom` gives its sum over atoms. ADReturn, ADBlocks and ADIndep use the same marginal masses. ADFibres gets these through ADTuple. ADMarton uses the shared products and entropy identities.
* [ADTupleStep](ADTupleStep.lean) obtains `Tuple.bsg` by applying the estimate from ADNoise once to the joint law. That estimate already averages over the values of the difference. The map identity rewrites the average as a sum over the original sample space. The tuple argument in ADTuple uses finite abelian groups killed by `q`.
* We revised headings and references to reflect the retained results. ADCharacters and ADImage use the common summation formula. ADSlope imports ADMixLower. ADCost, ADTensor and ADTilt import ADGrowth privately for nonnegativity of the logarithmic size. ADRelative, ADRestrict and ADSelect import ADBinary privately for point masses and the uniform law. ADReturn and ADTupleStep import ADNoise. ADSpread imports ADCharacters and ADImage. ADDeficit, ADRelative and ADSpectrum import ADRate. ADRelative now imports ADFourier privately. ADCost, ADNoise, ADPiece and ADProduct get the finiteness instance for additive subgroups from `Mathlib.Data.SetLike.Fintype`. This lets us omit the matrix rank import in ApproximateDuality. The other changes to imports keep proof dependencies private or drop redundant imports.

## Walsh correlation

We use [Inner Product against Low Probabilistic Rank, commit 18bf05d](https://github.com/benblackthorn/formalizations/tree/18bf05d67bf53618e6c2edfc1be082572a51fade/inner-product-probabilistic-rank), by Benedek Blackthorn. The extractor uses the weighted sum estimate in [WMultiTest](WMultiTest.lean), the gate estimate in [WGLevels](WGLevels.lean) and the individual leaf tests. Follow their imports to the planar wire inequality. The proofs are part of this project. The only direct dependencies fetched by Lake are Mathlib and PFR.

Of the 166 files used from the Walsh project, 138 match the originals byte for byte. Each changed file identifies its source after the module header. We omit statements and applications used only in that paper. The table gives the exact changes against the Walsh revision, including those in files adapted from OpenAI Math.

| Module | Original lines changed or removed | Lines added or revised here |
| --- | --- | --- |
| OAISharedCompound | 5, 47, 57–98 | 46 |
| OAISharedSpectralBooksFermion | 287–302, 346 | 330 |
| OAITensorDiagonalDSLGrid | 11 | None |
| OAITensorDiagonalDiskPanel | 4 | 5 |
| OAITensorDiagonalFinal | 7 | None |
| OAITensorDiagonalGrammarExpand | 10 | None |
| OAITensorDiagonalGrammarStep | 343 | None |
| OAITensorDiagonalGrammarZipper | 7–8, 113 | 7, 112 |
| OAITensorDiagonalPatchCrossing | 5–8, 36 | 5, 33 |
| OAITensorDiagonalPatchCut | 10 | None |
| OAITensorDiagonalPatchFinish | 9 | None |
| OAITensorDiagonalPatchStraighten | 9 | None |
| OAITensorDiagonalPatchUncross | 8 | None |
| OAITensorTropicalCrossing | 7 | None |
| WCorrelation | 4, 57–119 | 3–5 |
| WGAffine | 7, 27–57 | 2–4, 10 |
| WGWeights | 7, 113–123, 134–164 | 2–4, 10 |
| WGeoBase | None | 2–4, 51–54 |
| WGeoDiscount | 33–35, 190–193 | 2–4, 190 |
| WGeoEnds | 5, 16–20, 48–49 | 2–4, 9, 46–47 |
| WGeoEnergy | 58–61, 67 | 2–4, 66 |
| WGeoParseval | 15–21, 32, 38, 40 | 2–4, 28, 34–36, 38 |
| WGeoRank | 63–75 | 2–4, 11 |
| WGeoSample | 172, 177, 179, 217, 223–228 | 2–4, 175–184, 189, 191, 229, 235 |
| WGeoSparse | 49 | 2–4, 52 |
| WMultiFold | 5 | 2–4 |
| WVote | 40–50, 52, 65–66 | 2–4, 43–51, 53–54, 67–69 |
| WalshRank | 4–8, 10–14, 30, 55–57, 92–97, 100–106, 111, 207–221, 229–241, 248–260, 264–271, 347–359, 379, 390–395, 423–428, 469, 474–476, 486–520, 523–539 | 3–5, 7, 9, 25, 50, 91, 297, 375 |

### Proofs shared within the Walsh argument

* OAISharedCompound exposes its principal-minor formula. OAISharedSpectralBooksFermion applies that formula with the cardinality of `Fin n`. This replaces a second determinant expansion.
* WVote supplies the matrix factorization used in WGeoRank. WGeoSample and WGeoDiscount use the same matrix at the origin and its power identity.
* WGeoSparse exposes `tpWireOfAt` for WGeoEnds. WGeoBase supplies `Walsh.sum_chi_overlap` for WGeoEnergy and WGeoParseval. The latter also uses symmetry of the pairing.

### Definitions shared with the extractors

The names in the Walsh proof retain their meanings. In [WalshRank](WalshRank.lean) one public import of [PEBookCore](PEBookCore.lean) supplies the four Mathlib imports on lines 4–7 of the source. We define `Word` (line 30) by `PolylogExtractors.Word` and use `PolylogExtractors.EntryRank` as the body of `PRankOn` (lines 55–57). Thus the extractor and its Walsh estimate use the same binary words and the same distributional definition of rank.

Two type abbreviations in the planar proof also share a representation with the extractors. Relative to the Walsh revision, [OAITensorDiagonalPatchCrossing](OAITensorDiagonalPatchCrossing.lean) imports [PEBookTools](PEBookTools.lean) in place of its four direct Mathlib imports. Its wire label of width `w` uses `PolylogExtractors.Cuts.State w`, the finite type of size `2^w`. [OAITensorDiagonalGrammarZipper](OAITensorDiagonalGrammarZipper.lean) imports [PEBookCore](PEBookCore.lean) in place of the separate Finset import. Its stubs use `PolylogExtractors.Steps k`, pairs of an index `i` and a position below `k i`. The type abbreviations reduce to the same expressions as before.

With these imports the `gcongr` step in `cap_mono` in [OAITensorDiagonalGrammarStep](OAITensorDiagonalGrammarStep.lean) closes the goal. We removed the following `omega` on line 343 of the Walsh revision.

The shared imports also make seven individual Mathlib imports redundant. We removed the following lines of the Walsh revision. All seven module names begin with `OAITensorDiagonal`.

| Module suffix | Line | Import removed |
| --- | --- | --- |
| DSLGrid | 11 | Mathlib.Tactic.FinCases |
| Final | 7 | Mathlib.Tactic.NormNum |
| GrammarExpand | 10 | Mathlib.Tactic.Linarith |
| PatchCut | 10 | Mathlib.Tactic.Linarith |
| PatchFinish | 9 | Mathlib.Tactic.Ring |
| PatchStraighten | 9 | Mathlib.Order.Filter.AtTopBot.Archimedean |
| PatchUncross | 8 | Mathlib.Tactic.Linarith |

In OAITensorDiagonalDiskPanel the import of OAITensorDiagonalDiskEuler on line 4 of the Walsh revision is now private and follows the public import of OAITensorDiagonalDiskSpec. OAITensorTropicalCrossing obtains OAITensorTropicalTrajectory through the private import of OAITensorTropicalBlock, so we removed line 7 of the Walsh revision.

## Planar wire sources

[OpenAI Math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence) supplies the proof of the obstruction for planar wires. The source commit is `d8a83e95f2784780115951f4e26343f0de305676`. Its [Apache License 2.0](LICENSE) applies to the imported material and the adaptations.

### Finding the corresponding file

The 109 modules beginning with `OAIShared` or `OAITensor` follow the source tree below `lean/OAI/NumberTheory/Transcendence/`. Prefix the relative name with `OAI` and omit the directory separators. For instance [Tensor/Robust/BlockSpec.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/BlockSpec.lean) becomes [OAITensorRobustBlockSpec.lean](OAITensorRobustBlockSpec.lean).

[OAIWireData](OAIWireData.lean) collects the layout and wire data from `Tensor/Layout.lean` and `Tensor/Price.lean`. The independent statements in the Walsh paper use these same conditions.

[WiresAssembled](WiresAssembled.lean) combines the inputs to the obstruction in the order of [PadicLogarithms/Theorems.lean, lines 78–156](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L78-L156). It expands the intermediate applications directly. The proof stops at `BlockObstruction.assembled`. It uses no theorem about $p$-adic logarithms.

The proof of [finite averaging](WGeoAveraging.lean) follows the energy argument in [NoisyPrice](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/NoisyPrice.lean#L33-L66). The Walsh proof uses its own signed translations, crossing grid and correction by a sum of labels. It does not import the shared-label correlation theorem or the upstream grid implementation.

### Changes in the Walsh project

* The project builds the required arguments under Lean 4.37.1. The upstream project used Lean 4.34.1. Changes include the imports, visibility of declarations, names of local variables, documentation, formatting and proofs affected by elaboration. We dropped declarations outside the argument. Two redundant simplifier attributes on `empty_mem_states_nat` and `power_obj` were removed. The wire contraction named `TP.trace` upstream is `TP.contractWire` here.
* The shared wire definitions take the logarithm to base two by casting the natural number two to a real. This keeps the two elaborations identical. The proof of the size formula in [OAITensorPriceBasic](OAITensorPriceBasic.lean) simplifies that cast. [OAISharedPowerSpan](OAISharedPowerSpan.lean) unfolds the finite product explicitly.
* [OAITensorDiagonalBound](OAITensorDiagonalBound.lean) and [OAITensorDiagonalBoundCore](OAITensorDiagonalBoundCore.lean) supply arithmetic lemmas. In place of the upstream `diag_bound` tactic, 133 uses give explicit proofs with checked numerical grades and 23 use direct inequalities. The project requires no tactic extension for these estimates.
* Some estimates involve large powers of ten. The affected files raise the limit for evaluating exponents. Local settings for `linter.concreteInstances` allow propositions to be passed as class parameters. The assembly supplies their proofs explicitly. The replay profile in the complete supplement gives the file and reason for each setting.

### Reading the adapted comments

We kept the upstream names and corrected comments where the bounds, assumptions or references could be misread. The table groups these clarifications by filename. Within each row, append the names in the middle column to the prefix.

| Prefix | Modules | Clarification |
|---|---|---|
| `OAIShared` | Batcher | Period, cap on the number of ones and the position of each partner |
| `OAISharedSpectralBooks` | Energy, Fermion, Kernel | Inverse temperature, tail and energy bounds, the pairing matrix and the cutoffs for rows, modes and coefficient indices |
| `OAISharedSpectralBooks` | Rigidity, Sector | Dimension and nontriviality hypotheses, crossed costs and the sector parameter at the origin |
| `OAIShared` | ZariskiCurve | Fields of definition and the infinite-field hypothesis for specialization |
| `OAITensorDiagonal` | Bound, BoundCore, DSL, DSLLogic | Direction and validity of bounds, common upper estimates and the available reindexing and case rules |
| `OAITensorDiagonal` | Disk, DiskEuler, DiskPanel, DiskRouting, DiskSpec, DiskWindow | Finiteness, boundary order, torsion, the unique marked vertex and which windows can be replaced |
| `OAITensorDiagonalGrammar` | Knit, Spec | Matching maps, socket injectivity, terminal counts, local weights and compression budgets |
| `OAITensorDiagonal` | Host, HostCargo, HostSimulate, Jobs, Near | Size and speed hypotheses, magnitude bounds, the sign of the pin index, recovery from rows and the sum budget |
| `OAITensorDiagonalPatch` | Cut, Polygon, Spec, Uncross | Sufficient coordinate tests, the chord argument, width and leg conditions and the amount of energy decrease |
| `OAITensorDiagonalPhaseA` | Bus, Loom, Speed | Terminals per processor, hypotheses for regularity and evaluation, connectivity and local costs |
| `OAITensorDiagonalPhaseB` | Output, Profile, Slabs | Nonempty fibers, charge bounds, dependence on compression and the error modulo two at an allowed profile |
| `OAITensorDiagonalSeparator` | Fast, Progress, Spec, Tree | Parent labels, normalized load, the case of zero scale, actual size guarantees and the root condition |
| `OAITensorDiagonal` | Soup, SoupCalculus, SoupFast | Site dependence, finiteness, emission bounds, nonempty padding alphabet and simultaneous error |
| `OAITensor` | DualSymmetric, LayoutRestrictions, RobustBlockSpec | Alphabet and support conditions, the upstream span argument and quantifiers on precision, entropy and block counts |
| `OAITensor` | Price, PriceBasic, PricePower, PriceSums, PriceWidth | Width costs, repetition of one block, the length constraint and the asymptotic upper bound |
| `OAITensorTropical` | Laws, Object, Separation, Trajectory | Finite supersets, modular entries, additivity on products and linear upper bounds |
| `OAITensorWireGeometry` | Crossing, LogPrice, Realize | Nonzero summands, the site type and the separation quotient of a pseudometric |

## Independent statements

The [seven Challenges](README.md#where-to-compare) repeat the definitions used by their respective goals. Each file uses the same names for the elementary facts needed to interpret numerals. Without these scoped instances Lean can name the same fact after different declarations in the two compilations. The only theorem placeholders are the declarations selected for comparison. No proof or example imports a Challenge.
