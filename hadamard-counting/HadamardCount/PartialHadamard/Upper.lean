/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.PartialHadamard.Padding
public import HadamardCount.PartialHadamard.UpperRate
import HadamardCount.Counting.Multiscale.SquareBound

/-!
# The upper bound of Theorem 4.4(3)

Repeating the first row turns a `t × n` partial Hadamard matrix into an `n × n` sign matrix
whose Gram depends only on `t` and `n` (`HadamardCount.PartialHadamard.Padding`). The bound
for square sign realizations (`HadamardCount.SquareBound`) then gives
`log max(1, H(t, n)) ≤ C' n² / log(3n)` for `1 ≤ t ≤ n`.
-/

public section

namespace HadamardCount.PartialHadamard

/-- Theorem 4.4(3), first claim: there is `C' > 0` with
`log max(1, H(t, n)) ≤ C' n² / log(3n)` for all `1 ≤ t ≤ n`, including the orders with
`H(t, n) = 0`. -/
theorem partial_hadamard_count_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (t n : ℕ), 1 ≤ t → t ≤ n →
      Real.log (((max 1 (partialHadamardCount t n)) : ℕ) : ℝ) ≤
        C * (n : ℝ)^2 / Real.log (3 * (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := square_sign_realization_count_le
  have hln2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨2 * C * Real.log 2, by positivity, log_upper_of_count hC ?_⟩
  intro t n ht htn
  have ht0 : 0 < t := by omega
  apply le_trans _ (hbound n (paddedGram t n ht0))
  exact_mod_cast partialHadamardCount_le_paddedGram ht0 htn

end HadamardCount.PartialHadamard
