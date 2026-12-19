# Planar wire sources

[OpenAI Math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence) supplies the proof of the obstruction for planar wires. The source commit is `d8a83e95f2784780115951f4e26343f0de305676`. Its [Apache License 2.0](LICENSE) applies to the imported material and the adaptations.

## Finding the corresponding file

The 109 modules beginning with `OAIShared` or `OAITensor` follow the source tree below `lean/OAI/NumberTheory/Transcendence/`. Prefix the relative name with `OAI` and omit the directory separators. For instance [Tensor/Robust/BlockSpec.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/BlockSpec.lean) becomes [OAITensorRobustBlockSpec.lean](OAITensorRobustBlockSpec.lean).

[OAIWireData](OAIWireData.lean) collects the layout and wire data from `Tensor/Layout.lean` and `Tensor/Price.lean`. [WChallenge](WChallenge.lean) repeats these data so the comparison can run in a separate environment. The paper's definitions of visibility and cost expand the local supply condition on indices. See `cost_iff` in [WGeoBounds](WGeoBounds.lean).

[WiresAssembled](WiresAssembled.lean) combines the inputs to the obstruction in the order of [PadicLogarithms/Theorems.lean, lines 78–156](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L78-L156). It expands the intermediate applications directly. The proof stops at `BlockObstruction.assembled`. It uses no theorem about $p$-adic logarithms.

The proof of [finite averaging](WGeoAveraging.lean) follows the energy argument in [NoisyPrice](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/NoisyPrice.lean#L33-L66). The Walsh proof uses its own signed translations, crossing grid and correction by a sum of labels. It does not import the shared-label correlation theorem or the upstream grid implementation.

## Changes to the Lean sources

* The project builds the required arguments under Lean 4.37.1. The upstream project used Lean 4.34.1. Changes include the imports, visibility of declarations, names of local variables, documentation, formatting and proofs affected by elaboration. We dropped declarations outside the argument. Two redundant simplifier attributes on `empty_mem_states_nat` and `power_obj` were removed. The wire contraction named `TP.trace` upstream is `TP.contractWire` here.
* The shared wire definitions and their copy in the Challenge take the logarithm to base two by casting the natural number two to a real. This keeps the two elaborations identical. The proof of the size formula in [OAITensorPriceBasic](OAITensorPriceBasic.lean) simplifies that cast. [OAISharedPowerSpan](OAISharedPowerSpan.lean) unfolds the finite product explicitly.
* [OAITensorDiagonalBound](OAITensorDiagonalBound.lean) and [OAITensorDiagonalBoundCore](OAITensorDiagonalBoundCore.lean) supply arithmetic lemmas. In place of the upstream `diag_bound` tactic, 133 uses give explicit proofs with checked numerical grades and 23 use direct inequalities. The project requires no tactic extension for these estimates.
* Some estimates involve large powers of ten. The affected files raise the limit for evaluating exponents. Local settings for `linter.concreteInstances` allow propositions to be passed as class parameters. The assembly supplies their proofs explicitly. The replay profile in the complete supplement gives the file and reason for each setting.

## Reading the adapted comments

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
