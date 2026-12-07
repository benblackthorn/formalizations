/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.PartialHadamard
import HadamardCount.PartialHadamard.PartialHadamardBasic
import HadamardCount.PartialHadamard.PartialHadamardRates
import HadamardCount.PartialHadamard.UpperAsymptotics

/-!
# Theorem 4.4

`partial_hadamard_count` proves Theorem 4.4, the count of `t × n` partial Hadamard
matrices, in the form `PartialHadamardCountBounds` of `HadamardCount.Statements.Counting`.
Part (1) is proved in `HadamardCount.PartialHadamard.Basic`. The lower
bound of Part (2) is proved in `HadamardCount.PartialHadamard.Rates`, and its consequences
in `HadamardCount.PartialHadamard.Asymptotics` and
`HadamardCount.PartialHadamard.CriticalHeight`. Part (3) is proved in
`HadamardCount.PartialHadamard.Upper` and `HadamardCount.PartialHadamard.UpperAsymptotics`.
-/

public section

namespace HadamardCount.PartialHadamard

open Filter
open scoped Topology

/-- Theorem 4.4; its conjuncts follow the three parts.

Part (1): `H(2, n) = 0` if `2 ∤ n`, and `H(t, n) = 0` for `t ≥ 3` if `4 ∤ n`.

Part (2): there are `0 < c_* < 2 log 2` and `C_* > 0` with
`H(t, n) ≥ 2^(tn - t(t - 1)/4 · log₂(πn/8) - C_*(t + t³/n))` whenever `4 ∣ n` and
`1 ≤ t ≤ c_* n / log n`. Along sequences with `n → ∞`, `4 ∣ n` and `1 ≤ t ≤ n`: the
normalized entropy of `H(t, n)` tends to `1` if `t log n / n → 0`. If also
`t / log n → ∞`, the normalized entropy of `H_eq(t, n)` tends to `1`. Suppose that
`t log n / n ≤ c` eventually for some `0 < c ≤ c_*`. Then the normalized entropy of
`H(t, n)` is eventually positive and, for every `ε > 0`, eventually at least
`1 - c / (4 log 2) - ε`. For `0 < c ≤ c_*`,
`log H(⌊cn / log n⌋, n) ≥ (c log 2 / 8) n² / log n` for every large `n` with `4 ∣ n`.

Part (3): there is `C' > 0` with `log max(1, H(t, n)) ≤ C' n² / log(3n)` for
`1 ≤ t ≤ n`, and the normalized entropy of `H(t, n)` tends to `0` if
`t log n / n → ∞`. -/
theorem partial_hadamard_count : PartialHadamardCountBounds := by
  refine ⟨partial_hadamard_count_divisibility, ?_,
    partial_hadamard_count_upper, ?_⟩
  · obtain ⟨cₛ, Cₛ, hcₛ, hsmall, hCₛ, hLower⟩ := partial_hadamard_count_lower
    refine ⟨cₛ, Cₛ, hcₛ, hsmall, hCₛ, hLower, ?_, ?_, ?_, ?_⟩
    · intro n t hn h₄ hd hRate
      exact entropy_tendsto_one_of_lower hn h₄ (hd.mono fun _ hi => hi.1) hcₛ hLower hRate
    · intro n t hn h₄ hd hRate hLarge
      exact classEntropy_tendsto_one_of_lower hn h₄ hd hcₛ hLower hRate hLarge
    · intro n t hn h₄ hd c _ hcs hRate
      have hpos := hd.mono (fun _ hi => hi.1)
      have hfractions (ε : ℝ) (hε : 0 < ε) :=
        entropy_ge_of_lower hn h₄ hpos hcs hLower hRate hε
      refine ⟨hfractions, ?_⟩
      have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hhalf : c / (4 * Real.log 2) ≤ (1/2 : ℝ) := by
        apply (div_le_iff₀ (by positivity : 0 < 4 * Real.log 2)).2
        linarith
      filter_upwards [hfractions (1/4) (by norm_num)] with i hi
      linarith
    · intro n hn h₄ c hc hcs
      exact critical_height_log_lower hn h₄ hc hcs hsmall hLower
  · intro n t hn hd hRate
    exact entropy_tendsto_zero hn hd hRate

end HadamardCount.PartialHadamard
