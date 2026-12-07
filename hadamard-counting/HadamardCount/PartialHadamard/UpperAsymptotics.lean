/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Upper

/-!
# Theorem 4.4(3): normalized entropy tends to zero when `t log n / n → ∞`

The upper bound of Theorem 4.4(3) makes the normalized entropy of `H(t, n)` tend to `0`
along sequences with `n → ∞`, eventually `1 ≤ t ≤ n`, and `t log n / n → ∞`.
-/

public section

namespace HadamardCount.PartialHadamard

open Filter
open scoped Topology

/-- In Theorem 4.4(3), the normalized entropy of `H(t, n)` tends to `0` along sequences
with `n → ∞`, eventually `1 ≤ t ≤ n`, and `t log n / n → ∞`. The sequences can include
orders with `H(t, n) = 0`. -/
theorem entropy_tendsto_zero {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hdim : ∀ᶠ i in atTop, 1 ≤ t i ∧ t i ≤ n i)
    (hr : Tendsto (fun i => heightRate (t i) (n i)) atTop atTop) :
    Tendsto (fun i => partialHadamardEntropy (t i) (n i)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hUpper⟩ := partial_hadamard_count_upper
  exact entropy_tendsto_zero_of_upper hC hUpper hn hdim hr

end HadamardCount.PartialHadamard
