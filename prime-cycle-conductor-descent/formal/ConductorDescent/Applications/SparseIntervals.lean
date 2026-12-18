module

public import ConductorDescent.Applications.SparseInterval
import ConductorDescent.Applications.SparseEmpty
import ConductorDescent.Applications.SparseOne
import ConductorDescent.Applications.SparseTwo
import ConductorDescent.Applications.SparseThree
import ConductorDescent.Applications.SparseFour
import ConductorDescent.Applications.SparseFive0
import ConductorDescent.Applications.SparseFive40
import ConductorDescent.Applications.SparseFive80
import ConductorDescent.Applications.SparseFive120
import ConductorDescent.Applications.SparseFive160
import ConductorDescent.Applications.SparseFive200
import ConductorDescent.Applications.SparseFive240
import ConductorDescent.Applications.SparseFive280
import ConductorDescent.Applications.SparseFive320

/-!
# The complete nonsymmetric range

When the left mask has fifteen sites, the six possible
intersection sizes prescribe one interval each in the list
of signed differences.
-/

public section

namespace ConductorDescent.SparseRows

theorem five : Region 23108 334 14 5 := by
  exact (((((((five0.region.join five40.region).join
    five80.region).join
    five120.region).join
    five160.region).join
    five200.region).join
    five240.region).join
    five280.region).join
    five320.region

/-- All six possible intersection sizes. -/
theorem complete (k : ℕ) (hk : k ≤ 5) : Complete k := by
  have he : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨123989, 11, by decide +kernel, empty.region⟩
  · exact ⟨68476, 73, by decide +kernel, one.region⟩
  · exact ⟨68331, 145, by decide +kernel, two.region⟩
  · exact ⟨29273, 250, by decide +kernel, three.region⟩
  · exact ⟨29103, 170, by decide +kernel, four.region⟩
  exact ⟨23108, 334, by decide +kernel, five⟩

end ConductorDescent.SparseRows
