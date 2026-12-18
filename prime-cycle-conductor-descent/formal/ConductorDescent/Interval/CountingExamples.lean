module

import ConductorDescent.Interval.EightExamples
import ConductorDescent.Interval.FifteenExhaustion
public import ConductorDescent.Interval.Finish

/-!
# Counting on the exceptional time group

A mixed pair at eight forces a ternary pair to exist. The normalized
sets differ, and the larger one gives 547,200 ordered pairs.
-/

public section

namespace ConductorDescent.Examples

open Boundary

/-- Existence descends although the normalized sets differ. -/
theorem descent_at_eight :
    (legendrePairs 3 (CyclicTime 8)).Nonempty ∧
    normalizedPairs 15 (CyclicTime 8) ≠ normalizedPairs 3 (CyclicTime 8) := by
  have ft : FeitThompson (CyclicTime 8) := fun _ => inferInstance
  obtain ⟨r, _, _, _, only, _, _, _, _, ex, _⟩ :=
    interval_descent 15 3 (CyclicTime 8) (by decide) (by decide) (by decide +kernel)
      (by simp [CyclicTime]) (by simp [CyclicTime]) ft ⟨_, pairs_at_eight.1.1.1⟩
  have eq := only 3 (by decide) (by decide) (by simp [CyclicTime])
  refine ⟨eq.symm ▸ ex, fun wrong => pairs_at_eight.1.2 ?_⟩
  rw [← wrong]
  exact pairs_at_eight.1.1

/-- The phase count distinguishes all the normalized pairs from the ternary subset. -/
theorem ordered_at_eight :
    (legendrePairs 15 (CyclicTime 8)).encard = 547200 ∧
    (↑(15 ^ 2 : ℕ) * (normalizedPairs 3 (CyclicTime 8)).encard) = 86400 := by
  have ft : FeitThompson (CyclicTime 8) := fun _ => inferInstance
  have raw := (existence_and_counts 15 3 3 (CyclicTime 8) (by decide) (by decide)
    (by decide +kernel) (by simp [CyclicTime]) (by simp [CyclicTime])
    (by decide) (by decide) (by simp [CyclicTime]) ft).2.2.1
  rw [raw, (Interval.Eight.normalized_fifteen (root_primitive 15 (by decide))).2,
    pairs_at_eight.2]
  norm_num

end ConductorDescent.Examples
