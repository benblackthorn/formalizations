/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.PaddedPerRowCore
import HadamardCount.GramMatrix.HadamardMatrix

/-!
# The first bound of Theorem 3.1 from the second

Every Hadamard matrix of order `n` is a realization of `n I_n`, so the second bound
of Theorem 3.1 with `K = 1` bounds `H(n)`.
-/

public section

namespace HadamardCount.Counting

open Real Matrix
open scoped Real

/-- The second bound of Theorem 3.1 gives both bounds of Theorem 3.1:
`log max(1, H(n)) ≤ C n² / log(3n)` for `n ≥ 2`, and the second bound itself. -/
theorem multiscale_bound_of_multiscalePerRowBound (hperRow : MultiscalePerRowBound) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        logCount (HadamardCount.hadamardCount n) ≤ C*(n:ℝ)^2 / Real.log (3*(n:ℝ))) ∧
    MultiscalePerRowBound := by
  obtain ⟨C, hC, h⟩ := diagonal_families_of_multiscalePerRowBound hperRow
  refine ⟨⟨C, hC, ?_⟩, hperRow⟩
  intro n hn
  rw [hadamardCount_eq_ncard_signRealizations]
  exact h n hn _ (fun _ hA => hA.1)

end HadamardCount.Counting
