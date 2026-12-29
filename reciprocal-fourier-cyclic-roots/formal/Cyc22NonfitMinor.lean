module

public import Cyc22NonfitPhysicalGeometry

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Over

open Cyc22.LengthInterface

variable {q : ℂ} {U V : Shore} {l f : Bool} {X Y M N : Finset Key}

theorem smaller_rows (q : ℂ) {T : Shore} (sub : T⊆U) :
    (block q T V).rank ≤ (block q U V).rank := by
  let r : ↥T → ↥U := fun i => ⟨i.val,sub i.property⟩
  have e : block q T V = (block q U V).submatrix r id := by
    apply Matrix.ext
    intro i j
    rfl
  rw [e]
  exact Matrix.rank_submatrix_le _ _ _

end Over

end Grading

end Cyc22.Rect
