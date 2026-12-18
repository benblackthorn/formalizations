module

public import ConductorDescent.Applications.FoldedRegion
import ConductorDescent.Applications.FoldedRange10
import ConductorDescent.Applications.FoldedRange30
import ConductorDescent.Applications.FoldedRange31
import ConductorDescent.Applications.FoldedRange50
import ConductorDescent.Applications.FoldedRange51
import ConductorDescent.Applications.FoldedRange52

/-!
# The complete reflected range

Only odd intersection sizes occur. Orienting the common part
leaves six regions, each with checked endpoints.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

theorem complete (j k : ℕ) (hk : k ≤ 5) (hj : 2 * j ≤ k) : Complete j k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (by decide +kernel)
  · rw [show j = 0 by omega]
    exact .inr ⟨68549, 55440, by decide +kernel, range_1_0⟩
  · exact .inl (by decide +kernel)
  · refine .inr ⟨29523, 38808, by decide +kernel, ?_⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact range_3_0
    exact range_3_1
  · exact .inl (by decide +kernel)
  refine .inr ⟨23442, 5544, by decide +kernel, ?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact range_5_0
  · exact range_5_1
  exact range_5_2

end ConductorDescent.Folded
