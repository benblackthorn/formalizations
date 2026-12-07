/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.PartialHadamard
import HadamardCount.PartialHadamard.Extension.GoodExtensionCount
import HadamardCount.PartialHadamard.PartialHadamardRates

/-!
# Lemmas 4.2 and 4.3

`good_extension_count` proves Lemma 4.2 (`GoodExtensionCount`), and
`stopped_process_survival` proves Lemma 4.3 (`StoppedProcessSurvival`) from
`process_extension`, which applies Lemma 4.2 along the row process. Both take supported
nets for `n ≥ 10^32` with `4 ∣ n` and `1 ≤ t ≤ c_* n / log n`, where `c_*` is `cStar`.
-/

public section

namespace HadamardCount.PartialHadamard
open Filter MeasureTheory
open scoped BigOperators Topology

/-- Lemma 4.2. Let `n ≥ n₁ = 10^32` with `4 ∣ n` and `1 ≤ k ≤ t ≤ c_* n / log n`.
Take supported nets `nets : SupportedNets n t` and a `k × n` partial Hadamard matrix `A`
with first row `1_n`. If `A` is good relative to `nets` (`IsGood nets A`), then
(1) `ext(A) ≥ (6/25) 2^n (8/(πn))^(k/2) e^(-k²/(2n))`; and
(2) a uniform sign vector `x` orthogonal to every row of `A` has
`E[e^(x·v)] ≤ 3 e^(‖v‖²)` for `‖v‖_∞ ≤ 1`, and `E[e^((x·w)²/100)] ≤ 11/5` for every unit
vector `w` supported on a set `S` of columns. -/
theorem good_extension_count : GoodExtensionCount := by
  intro k n t A hn hk hkt hdiv hT hA hNormalize nets hGood
  have h := good_extension_count_of_good A hn hk hkt hdiv hT hA hNormalize nets hGood
  refine ⟨h.1,h.2.1,?_⟩
  intro S w hw
  exact h.2.2 w hw.1.le

/-- Lemma 4.3. Let `n ≥ n₁ = 10^32` with `4 ∣ n` and `1 ≤ t ≤ c_* n / log n`.
Choose supported nets `nets : SupportedNets n t`. At every prefix where `rowProcess nets`
continues, it has a choice of next row. The process uses goodness relative to `nets` and
loses at most `1/2` in total through height `t`, so `P(τ ≤ t) ≤ 1/2`. -/
theorem stopped_process_survival : StoppedProcessSurvival :=
  fun hn h₄ _ ht nets => ⟨rowProcess_nonempty nets _ (process_extension hn h₄ ht nets),
    stopped_process_survival_of_nets hn h₄ ht nets⟩

end HadamardCount.PartialHadamard
