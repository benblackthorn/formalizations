# Optimal-Length Two-Source and Strong Sumset Extractors at Polylogarithmic Entropy

Benedek Blackthorn

## Reading the statements

Begin with [the mathematical statements](PEBookResults.lean). Each selected proposition in the namespace `PolylogExtractors.Paper` has a theorem of the same short name in `PolylogExtractors.Verified` in [PEProofs.lean](PEProofs.lean). For instance, `Verified.length` has type `Paper.length`. Its proof is `Maximum.lengths`. The [component map](component-map.json) gives all three names for every result. The [alignment table](formalization.yaml) gives the location and mathematical content of each result, including the auxiliary estimates. The seven comparison files below repeat the relevant definitions and statements using only Mathlib.

### Two independent inputs

A word is a vector over the field of two elements. We draw two n-bit words X and Y independently. Their point probabilities are bounded by 2^(−k₁) and 2^(−k₂). The thresholds k₁ and k₂ are integers between 0 and n. Write k for their minimum. The observation width u and rank parameter ρ are nonnegative integers. All logarithms here have base two.

The observer learns a u-bit label A(X,Y). Put z = u+4. For **each** value i of the label, take the matrix with entry 1 where A(x,y) = i and −1 elsewhere. Some random complex matrix of rank at most 2^((ρ+1)z) must equal that entry with probability at least 1−2^(−z) for each fixed pair (x,y). Every draw must obey the rank bound. A label of either word alone qualifies with ρ = 0. The theorem `observed` converts the more familiar error 1/3 convention into this one.

| Input to the map | What the observer retains | Available bits h | Ambient bits D |
| --- | --- | ---: | ---: |
| (X,Y) | A | k₁+k₂ | 2n |
| X+Y | (Y,A) | k₁ | n |

At equal thresholds the **same** sum map also works with (X,A) retained. Write q = D−h+u. The joint law of the output and the retained data must be within total variation ε of an independent uniform output together with the same retained data. The evaluator does not get the laws, the label or its rule.

### Length and error

Take n ≥ 1 and write Λ = 20 + ⌈log(2n)⌉. For k > 0 set R(k,ρ) = min{(ρ+Λ²)²,(ρ+1)²(n/k)^A₀} for an absolute positive integer A₀. Set r = 2b−2, an integer at least zero, and ε = 2^(−b). The sufficient condition in `Maximum.Goal.standard` is

```text
k ≥ C min{(Λ+u+r)R(k,ρ), (ρ+1)²(Λ+q+r)}.
```

The constants in these conditions are independent of the two distributions. The ordinary length h−u−r is always attainable in this range. It is optimal when q ≥ 4. The theorem `length` supplies both a map of ordinary length and one attaining the full optimum. Use the following rules for q < 4.

* At b = 1 add one bit if q ≤ 1 and none if q ≥ 2.
* At b > 1 and q = 0 take D bits.
* At b > 1 and 1 ≤ q ≤ 3 add one bit when q = 1, when q = 2 and either u = 0 or b ≥ 5/2, or when q = 3, u = 0 and b = 3/2. Add a second bit exactly when q = 1, u = 0, b = 2 and the problem concerns either pairs or a sum with k₂ = n.

For the error at ordinary length, let λ = 2^r and J = 2^u. In `profile` distribute total mean Jλ among J counts, each binomial with 2^q λ trials. The expected positive part of the difference between each mean and its count, summed and divided by Jλ, is the deficit. Maximize it over all allocations. The upper and lower comparisons are finite, with the moment order H and sampling losses displayed in Theorem 1.2. The theorem `population` bounds the increase on replacing the binomials by Poisson laws. For J = 2 and λ = 1 the Poisson optimum has unequal means. Theorem `twoClasses` places the smaller share between 0.30530 and 0.30532 and the optimum between 0.40634 and 0.40635. Existence of an optimum is also proved in [PELargest.lean](PELargest.lean).

The finite comparison in `JointCells.Screen` uses a positive multiple H of four. Write V = 2^(q+r), d = 1+max{0,q+r−⌊log H⌋} and a = ⌈log max{2,min{H,V}}⌉. Its threshold is

```text
k ≥ C min{H⁶ ⌈log(2H)⌉ (Λ+u+r)R(k,ρ), (ρ+1)²(Λ+Hda)}.
```

### Changed inputs and the last bit

Take k₁ = k₂ = k₀, and fix t ≥ 1 pairs of separate functions on X and Y. Report a marker when the changed argument equals the original argument, and otherwise the extractor output on the changed argument. For sums compare the sums. The observer retains either input, A and the entire list. Write N = t+1 and R₀ = ⌈R(k₀/N,ρ)⌉. For integer b ≥ 1 assume

    k₀ ≥ C(Λ+b+u)N⁶ ⌈log(2N)⌉ R₀ (1+⌈log(2+N R₀)⌉).

The theorem `changes` supplies the construction and the short-list converse at length m = ⌊(k₀−u−2b+2)/N⌋. The theorem `rounding` bounds the optimum by m+1 and gives criteria for each value. In particular m is optimal at t = 1, and when b ≥ 2 and t ≤ 2^b. The general finite test can leave two consecutive remainders undecided. At error one half and fixed t the eventual rounding rule in `extraBit` uses the stronger growth hypothesis of Theorem 16.1. The comparison `exactHalf` isolates its converse.

The two tests that exclude an extra bit in `ListCase` use the slack s = N(m+1)−(k₀−u+3−2b). Put t₀ = 1 if b = 1 and t₀ = 2^b otherwise. The first test is s ≥ (t−t₀)log(1/(1−ε)). For x = (1−ε)/t ≤ ε the blocked test is ε·2^s(1−ε+x)^N/x ≥ 7/4. Neither test is needed for an onto sum map or a pair map that is onto on at least one row or column. Global surjectivity of a pair map alone does not give that condition.

### Highly unequal entropies and applications

* Theorem `density` deals with a disclosed input of entropy at least (1/2+γ)n, 0 < γ < 1/2, and k₁ ≤ n/2. The optimal ordinary sum length already holds for k₁ ≥ Cγ(Λ+u+r+w). Here each label indicator is a sum of products of bounded functions of the two inputs, with coefficient mass at most 2^w. The decomposition can vary over a partition of the Y space. Lean uses labels of ⌈γn/4⌉ bits, enough for the 2^(γn/4) parts in the paper. The symbol ρ in the dense statements denotes w.
* For `rational` fix 0 < γ < 1/2 and a degree bound D ≥ 1. Take k₀ = k₁ ≤ n/2, k₂ ≥ (1/2+γ)n, N = t+1 and the list length m above. It suffices that k₁ ≥ C(γ,D)[N²⌈log(2N)⌉(Λ+b+u)+Nw]. The first changes are arbitrary. On each part, the second changes are rational functions of degree at most D in common field coordinates. These coordinates use the trinomial power basis followed by a bounded number of quadratic extensions. `Coordinates.leastTower` takes the smallest available degree at least n. It is at most 2n on the promised range. In `column` the second input is uniform and all its changes take one common constant value.
* For `shifts` take 0 < γ < 1/4, k₁ ≤ n/2 and B = Λ+u+r. Require k₂ ≥ (3/4+γ)n. Alternatively, for a fixed integer Δ ≥ 4 take k₂ ≥ (1/2+γ)n + Δ and restrict the support of Y to a set S with |S+S+S| ≤ 2^(k₂+Δ). The read budget is k₁ ≥ Cγ[B(1+⌈log max{1,⌈n/B⌉}⌉)+w]. The pair length is k₁+k₂−u−r. For sums we disclose X and require n−k₂+u ≥ 4 for the optimal length k₂−u−r. The partwise weight bound still refers to a partition of the Y space.
* The families in `hierarchy` fix depth and a size exponent before selecting constants. In Corollary 1.4 take u = 1 and b ≥ 2 under the entropy bound of Theorem 1.1, with C sufficiently large. The explicit map gives h+1−2b bits. For every balanced Boolean predicate of this output, its sign on any 2^k₁ by 2^k₂ submatrix has complex probabilistic rank greater than 2^ρ at pointwise error 1/3 (`prediction`).
* The continuation theorem `cut` applies to a random path through a small-space generator or a strongly read-once linear branching program on a uniform input. It keeps information beyond the output of the computation. Each of `space`, `programs` and `rate` pairs `cut` with a parameter estimate.
* Consider perfectly correct codes with m ≥ 1 message bits at error 2^(−b), b ≥ 1. The target distribution of the transcript and reports is the one obtained from two uniform n-bit states. The guarantee holds on **each** input message. The protocol can send ℓ bits each way. With one report the construction needs positive slack g = n−m−ℓ ≥ C(b+Λ)R(g,0). Privacy of the transcript alone forces m+ℓ+2b ≤ n+7 for 1 ≤ ℓ ≤ n.
* For t reports a batch fixes all maps after the transcript. With feedback a later map can use earlier reports, including markers and rejections. Each request acts on the original states. For b ≥ 2, even a single marker forces m ≤ n. The finite estimates in `capacity` give the limits in `capacityUpper` and `achievableRates`. If ℓ/n tends to α < 1, the limiting rates for fixed t at vanishing error are (1−α)/(t+1) in a batch and (1−α)/(2t) with feedback. The explicit batch construction for even t approaches (1−α)/(t+2). The optimum for even t uses the existence result `batch`, which has no running-time guarantee. The theorem `oneToMany` covers a separate simulation convention allowing copies of the message.

## Where to compare

Each configuration below uses [PEProofs.lean](PEProofs.lean) as its solution. The 64 targets are disjoint. A family may use definitions also present in other files.

| Family | Challenge | Targets | Configuration |
| --- | --- | ---: | --- |
| Output length and finite deficit | [PELengthChallenge](PELengthChallenge.lean) | 12 | [length](comparator-length.json) |
| Observations, prediction and continuation | [PEApplicationsChallenge](PEApplicationsChallenge.lean) | 14 | [applications](comparator-applications.json) |
| Short seed and linear maps | [PESeedChallenge](PESeedChallenge.lean) | 9 | [seed](comparator-seed.json) |
| Weighted estimates and moments | [PEMomentsChallenge](PEMomentsChallenge.lean) | 6 | [moments](comparator-moments.json) |
| Dense inputs | [PEDenseChallenge](PEDenseChallenge.lean) | 7 | [dense](comparator-dense.json) |
| Changed inputs and rounding | [PEChangesChallenge](PEChangesChallenge.lean) | 8 | [changes](comparator-changes.json) |
| Codes and communication | [PECodesChallenge](PECodesChallenge.lean) | 8 | [codes](comparator-codes.json) |

## Build and inspect

Use Git and [Elan](https://github.com/leanprover/elan) with network access for the first build. Run the commands in the directory containing this file. Elan reads [lean-toolchain](lean-toolchain) and installs the official Lean release on first use. To install it explicitly, run `elan toolchain install leanprover/lean4:v4.37.1`.

```sh
lean --version
export LEAN_NUM_THREADS=2
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake --no-cache --keep-toolchain --wfail build
lake --no-cache --keep-toolchain build \
  PEApplicationsChallenge PEChangesChallenge PECodesChallenge \
  PEDenseChallenge PELengthChallenge PEMomentsChallenge PESeedChallenge
```

Both examples use two Lean threads. Run the comparisons in sequence to reuse the compiled dependencies. On machines with limited memory, set `LEAN_NUM_THREADS=1` in both examples and change `--jobs=2` to `--jobs=1` for con-ron. Lake 4.37.1 requests four threads for nanoda.

Use Lean 4.37.1 and the revisions in [lake-manifest.json](lake-manifest.json). The Mathlib 4.37.1 release at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` uses the same Lean version. The commands build all dependencies from source. Allow time and disk space for the first build.

The [Lake configuration](lakefile.toml) also pins PFR. This directory includes the parts of *Approximate Duality* and *Inner Product against Low Probabilistic Rank* used in the proofs. The [source notes](PROVENANCE.md) give the revisions and identify the adaptations.

[PEExamples](PEExamples.lean) imports the solution and examples. Each of the seven Challenges imports only Mathlib. The files contain 64 deliberate theorem placeholders in total. Expect one warning per selected name from the second build. Never import a Challenge together with the solution or with another Challenge. They define some of the same names independently.

To inspect the length theorem, the effect of rounding and the axiom dependencies, run

```sh
lake env lean --stdin <<'LEAN'
import PEExamples
#print PolylogExtractors.Paper.length
#print PolylogExtractors.Maximum.Goal.standard
#print PolylogExtractors.Construct
#print PolylogExtractors.Low
#print PolylogExtractors.Observed
#print PolylogExtractors.Paper.changes
#print PolylogExtractors.Paper.rounding
#print PolylogExtractors.Verified.length
#print axioms PolylogExtractors.Verified.seed
#print axioms PolylogExtractors.Verified.length
#print axioms PolylogExtractors.Verified.rounding
LEAN
```

Inspect the types as well as the axiom lists. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [source notes](PROVENANCE.md) identify the imported proofs and the changes to them.

### Comparing the statements

For a separate check, use an unprivileged Linux account with Git, Python 3, [Elan](https://github.com/leanprover/elan) and bubblewrap. Start in a fresh copy of the directory containing this README and `lakefile.toml`, with no `.lake` directory. Review the package, its dependencies and each Challenge first. Use `lake help comparator` for the sandbox and trust assumptions. Select the configuration explicitly. For example, `lake comparator --config=comparator-length.json` checks the length family with Lean.

To check all 64 statements with Lean, nanoda and verified con-ron, run the following **instead**. The temporary configuration selects the two extra kernels shipped with Lean. It runs con-ron in verified mode with two workers. The build needs access to the pinned dependencies.

```bash
(
  set -eu
  export MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=2
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  for config in comparator-*.json; do
    printf '%s\n' "$config"
    python3 -I -S -B - "$(lean --print-prefix)" "$tmp/config.json" "$config" <<'PY'
import json
import sys
from pathlib import Path

tools = Path(sys.argv[1]) / "bin"
config = json.loads(Path(sys.argv[3]).read_text())
config["external_kernels"] = {
    "nanoda": [str(tools / "nanoda_bin")],
    "con-ron": [str(tools / "con-ron"), "--jobs=2", "--verified"],
}
Path(sys.argv[2]).write_text(json.dumps(config))
PY
    lake comparator --config="$tmp/config.json"
  done
)
```

In each run check the selected names and the three kernel results. Comparator tests whether the proved statements agree with the Challenge. Deciding whether both express the intended mathematics requires a separate reading of the article.

## Finding a proof

Read the proof-free definitions in import order. [PEBookCore](PEBookCore.lean) starts with probability, pointwise rank and program semantics. [PEBookTools](PEBookTools.lean) gives the experiments and the algorithmic promises. [PEBook](PEBook.lean) includes the estimates for the two entropy regimes. [PEBookReports](PEBookReports.lean) describes multiple reports and their possible simulators. [PEBookResults](PEBookResults.lean) assembles the propositions. Use [PEProofs](PEProofs.lean) to go from one of these propositions to its proof. The table below gives the short name after `PolylogExtractors.Verified`, the source location and the module containing its proof. The rows group related arguments. Several results share a proof. The [component map](component-map.json) pairs each claim identifier with its statement, proof and comparison theorem.

[PEExamples](PEExamples.lean) imports the proof and all witness modules. To inspect a witness, start with the example file and follow its imports. For instance, `PolylogExtractors.Sample.affine_applied` gives arbitrarily large translated hyperplanes missing zero and evaluates the conclusion on them. These examples are separate from the proofs for all inputs.

| Theorem | Location | Proof after `PolylogExtractors.` | Module |
| --- | --- | --- | --- |
| `widths` | Section 1 | `Output.widths` | [PEOutput](PEOutput.lean) |
| `denseWidths` | Sections 1 and 15 | `Output.dense_widths` | [PEOutput](PEOutput.lean) |
| `cutWidths` | Section 1 | `Output.cut_widths` | [PEOutput](PEOutput.lean) |
| `length` | Theorem 1.1 | `Maximum.lengths` | [PESharpReserves](PESharpReserves.lean) |
| `quarter` | Section 1 | `Sample.quarter_boundary` | [PEQuarter](PEQuarter.lean) |
| `affineSource` | Section 1 | `Results.affineSource` | [PEConsequences](PEConsequences.lean) |
| `observed` | Section 1 | `Question.single` | [PEHarvestRank](PEHarvestRank.lean) |
| `adaptive` | Section 1 | `Question.adaptive` | [PEHarvestRank](PEHarvestRank.lean) |
| `protocol` | Section 1 | `Question.protocol` | [PEQuestionHalf](PEQuestionHalf.lean) |
| `eventRank` | Section 1 | `Question.rank` | [PEQuestionHalf](PEQuestionHalf.lean) |
| `affineTest` | Section 1 | `Question.affine` | [PESharpChanges](PESharpChanges.lean) |
| `circuitRank` | Section 1 | `Question.read_circuits` | [PESharpChanges](PESharpChanges.lean) |
| `profile` | Theorem 1.2 | `Results.profile` | [PEConsequences](PEConsequences.lean) |
| `population` | Section 1 | `JointCells.population_gap` | [PEApplicationsMove](PEApplicationsMove.lean) |
| `twoClasses` | Section 1 | `Proofs.split` | [PEHonestMean](PEHonestMean.lean) |
| `changes` | Theorem 1.3 | `Headline.constructions` | [PEConsequences](PEConsequences.lean) |
| `prediction` | Corollary 1.4 | `Harvest.result` | [PEChangeCurveEasyAnd](PEChangeCurveEasyAnd.lean) |
| `hierarchy` | Section 1.5 | `Results.hierarchy` | [PEConsequences](PEConsequences.lean) |
| `cut` | Corollary 1.5 | `Results.cut` | [PEConsequences](PEConsequences.lean) |
| `space` | Section 1 | `Results.space` | [PEConsequences](PEConsequences.lean) |
| `programs` | Section 1 | `Results.programs` | [PEConsequences](PEConsequences.lean) |
| `rate` | Section 1 | `Results.rate` | [PEConsequences](PEConsequences.lean) |
| `negligible` | Section 1 | `Harvest.Scale.negligible` | [PEApplicationsMove](PEApplicationsMove.lean) |
| `seed` | Theorem 2.1 | `Headline.seed` | [PEJointChangesWidths](PEJointChangesWidths.lean) |
| `reads` | Lemma 3.1 | `staggered_reads` | [PEThickReach](PEThickReach.lean) |
| `slope` | Lemma 4.1 | `Proofs.oneSlope` | [PEOneSlopeEnd](PEOneSlopeEnd.lean) |
| `product` | Section 4.2 | `Results.product` | [PEConsequences](PEConsequences.lean) |
| `distinct` | Section 8 | `Lift.distinct_profile` | [PEVaryRowCombine](PEVaryRowCombine.lean) |
| `advice` | Lemma 5.1 | `Comparison.advice` | [PEExactGridCosts](PEExactGridCosts.lean) |
| `separation` | Lemma 5.2 | `slopeSeparation` | [PEArcProof](PEArcProof.lean) |
| `alignment` | Lemma 5.3 | `graphAlignment` | [PEArcProof](PEArcProof.lean) |
| `tags` | Section 6 | `maskTaggedProducts` | [PEGridEntryProgram](PEGridEntryProgram.lean) |
| `selector` | Theorem 7.1 | `jointProjectionSelector` | [PEGridEntryProgram](PEGridEntryProgram.lean) |
| `expansion` | Lemma 8.1 | `Grid.expansion` | [PEDirectionPath](PEDirectionPath.lean) |
| `directions` | Lemma 8.2 | `Results.directions` | [PEConsequences](PEConsequences.lean) |
| `moments` | Lemma 9.1 | `JointCells.Frame.Ready.law` | [PEJointCellsSumFresh](PEJointCellsSumFresh.lean) |
| `levels` | Proposition 10.1 | `Bin.both_laws` | [PESharpLevels](PESharpLevels.lean) |
| `parity` | Section 10 | `Harvest.Parity.example_law` | [PEChangeCurveEasyAnd](PEChangeCurveEasyAnd.lean) |
| `lower` | Section 11 | `Shortfall.profile` | [PEShortfallProfile](PEShortfallProfile.lean) |
| `reverse` | Section 11 | `Shortfall.other_order` | [PEShortfallProfile](PEShortfallProfile.lean) |
| `half` | Proposition 11.1 | `Recovery.criterion` | [PEQuestionHalf](PEQuestionHalf.lean) |
| `rounding` | Theorem 12.1 | `Results.rounding` | [PEConsequences](PEConsequences.lean) |
| `labels` | Lemma 12.2 | `Proofs.labels` | [PEChangeCurveScore](PEChangeCurveScore.lean) |
| `margin` | Lemma 12.3 | `Proofs.margin` | [PEExpandedOccupancy](PEExpandedOccupancy.lean) |
| `second` | Lemma 13.1 | `Expanded.Experiment.centered` | [PEQuestionHalf](PEQuestionHalf.lean) |
| `last` | Section 14 | `Tilt.lastBit` | [PEChangeCostPrice](PEChangeCostPrice.lean) |
| `reserved` | Section 12 | `Proofs.reserved` | [PESharpChanges](PESharpChanges.lean) |
| `density` | Theorem 15.1 | `Density.result.1` | [PEExpandedBudget](PEExpandedBudget.lean) |
| `rational` | Theorem 15.1 | `Coordinates.dense_lists` | [PECodecSalt](PECodecSalt.lean) |
| `column` | Theorem 15.1 | `Coordinates.column_bounds` | [PECodecSalt](PECodecSalt.lean) |
| `characterSum` | Section 15 | `Dense.Weil.character_sum` | [PEDensePowerBudget](PEDensePowerBudget.lean) |
| `characterSumComplex` | Section 15 | `Dense.Weil.character_sum_complex` | [PEDensePoleWeights](PEDensePoleWeights.lean) |
| `shifts` | Theorem 15.2 | `Density.result.2` | [PEExpandedBudget](PEExpandedBudget.lean) |
| `curve` | Theorem 16.1 | `ChangeCurve.attained` | [PEChangeCurveExponential](PEChangeCurveExponential.lean) |
| `extraBit` | Corollary 16.2 | `ChangeCurve.half_attained` | [PEDenseInversion](PEDenseInversion.lean) |
| `exactHalf` | Corollary 16.2 | `ChangeCurve.Case.half_converse` | [PEDenseInversion](PEDenseInversion.lean) |
| `coding` | Theorem 17.1 | `SplitState.one_report` | [PEArcProof](PEArcProof.lean) |
| `feedback` | Theorem 17.2 | `SplitState.all_programs` | [PECodecMany](PECodecMany.lean) |
| `reportsBound` | Theorem 17.2 | `SplitState.manyConverse` | [PECodecManyConverse](PECodecManyConverse.lean) |
| `oneToMany` | Section 17.5 | `SplitState.oneToMany` | [PECopySymbolEnd](PECopySymbolEnd.lean) |
| `batch` | Proposition 17.3 | `SplitState.randomBatch` | [PECodecRandomBatch](PECodecRandomBatch.lean) |
| `capacity` | Corollary 17.4 | `SplitState.margins` | [PECapacity](PECapacity.lean) |
| `capacityUpper` | Corollary 17.4 | `SplitState.capacity_upper` | [PECapacityRates](PECapacityRates.lean) |
| `achievableRates` | Corollary 17.4 | `SplitState.achievable_rates` | [PECapacityRates](PECapacityRates.lean) |

## Credit and licence

See [the source notes](PROVENANCE.md) for the dependencies and changes. The [Apache License 2.0](LICENSE) covers the project. The original work is also available under the [MIT licence](LICENSE-MIT). The MIT option excludes OpenAI Math sources and their adaptations.
