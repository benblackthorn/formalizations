# Proof sources

Benedek Blackthorn wrote the original papers. The PE modules formalize this paper. The AD modules supply the repeated-sum estimate used in the partition argument. Both sets of files are available under either Apache-2.0 or MIT. See [LICENSE](LICENSE) and [LICENSE-MIT](LICENSE-MIT).

## Approximate duality

The source is [Approximate Duality, commit 18bf05d](https://github.com/benblackthorn/formalizations/tree/18bf05d67bf53618e6c2edfc1be082572a51fade/approximate-duality), by Benedek Blackthorn. We compile the portion needed for the repeated-list estimate in ADResults with Lean 4.37.1 and the Mathlib and PFR revisions in lake-manifest.json. The original project used Lean 4.37.0.

Of the 37 modules, 15 are byte for byte the originals. Each changed file has a source notice. The table lists the lines we removed, including blank lines, by their original numbers. We omit the applications to matching vectors and matrix lifts and the reduction to binary rectangles. All retained proofs have their original bodies.

| Module | Lines removed in the source revision |
| --- | --- |
| ADBinary | 4, 6–9, 15–139, 147–154, 161–184, 186–218 |
| ADCharacters | 528–557, 559–564, 579–582, 587–652 |
| ADCost | 76–80 |
| ADImage | 89–103, 112–120 |
| ADLog | 78–85 |
| ADMarton | 78 |
| ADNoise | 467–470, 552–572 |
| ADPiece | 81–207 |
| ADProduct | 352–357, 363–372, 397–411, 443–451 |
| ADRelative | 4 |
| ADRestrict | 3–4 |
| ADResults | 3–5, 8–9, 15–16, 23–49, 54–97 |
| ADReturn | 107–121, 129–186, 335–340, 541–623, 843–857, 860–969 |
| ADSpread | 4, 74–108 |
| ADTensor | 3 |
| ADTuple | 14–24 |
| ADTupleStep | 4 |
| ApproximateDuality | 4–5, 80–97, 105–153, 172–1072, 1139–1318 |

We revised the introductions to ADBinary and ADResults. ADSpread now imports ADCharacters and ADImage directly. ADRelative imports ADFourier privately in place of ADRestrict. ADCost, ADNoise, ADPiece and ADProduct obtain the finiteness instance for additive subgroups from `Mathlib.Data.SetLike.Fintype`. These four direct imports let us omit the matrix rank import from ApproximateDuality.

We separate the imports needed for statements from those needed only inside proofs. ADCharacters and ADReturn now import ApproximateDuality directly. ADDeficit, ADRelative and ADSpectrum import ADRate directly. In each case the direct import is public. The table lists the earlier imports we made private, grouping the public imports first in each file.

| Module | Imports made private |
| --- | --- |
| ADCharacters | ADSigns, ADMixLower |
| ADDeficit | ADPiece, ADTilt, ADProjection, ADRestrict |
| ADIndep | ADConditional, ADFibres |
| ADRelative | ADProjection |
| ADResults | ADIndep, ADRelative, ADSpectrum, ADDeficit, ADTensor |
| ADReturn | ADGrowth, ADMixLower |
| ADSelect | ADPiece |
| ADSpectrum | ADProjection, ADSpecMoment, ADSelect, ADHalving |
| ADTensor | ADCount |
| ADTupleStep | ADGrowth |

## Walsh correlation

We use [Inner Product against Low Probabilistic Rank, commit 18bf05d](https://github.com/benblackthorn/formalizations/tree/18bf05d67bf53618e6c2edfc1be082572a51fade/inner-product-probabilistic-rank), by Benedek Blackthorn. The extractor uses the weighted sum estimate in [WMultiTest](WMultiTest.lean), the gate estimate in [WGLevels](WGLevels.lean) and the individual leaf tests. Follow their imports to the planar wire inequality. The proofs are part of this project. The only direct dependencies fetched by Lake are Mathlib and PFR.

Of the 166 files used from the Walsh project, 149 are byte for byte the originals. The first five changed files omit the following ranges of lines, counted at the linked revision. These cuts remove statements and applications used only in that paper and unnecessary imports. The retained proofs have their original bodies except for one redundant tactic described below.

| Module | Lines removed in the source revision |
| --- | --- |
| WCorrelation | 4, 57–119 |
| WGAffine | 27–57 |
| WGWeights | 113–123, 134–164 |
| WMultiFold | 5 |
| WalshRank | 4–8, 92–97, 101–107, 207–221, 229–241, 248–260, 265–272, 347–359, 391–396, 424–429, 475–477, 486–520, 523–539 |

Each of the fifteen changed files has a source notice after the module header. We shortened the following headings to describe what remains.

| Module | Original lines of revised headings |
| --- | --- |
| WGAffine | 7 |
| WGWeights | 7 |
| WalshRank | 10–14, 111, 379, 469 |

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

The [seven Challenges](README.md#where-to-compare) repeat the definitions used by their respective goals. Their only theorem placeholders are the declarations selected for comparison. No proof or example imports a Challenge.
