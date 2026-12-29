module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Constructions.SumProd


public section

/-! Finite clock sheets. No smooth group, quotient, or finite-index API.
The connectedness input concerns the projected seed tenth power only. -/

namespace Butson.ConnectedSheet

variable {D P : Type*} [Group D] [Group P] [TopologicalSpace D]
  [TopologicalSpace P] {L : Subgroup (D × P)}

/-- Points in the first factor lying over the specified second coordinate. -/
def sheet (L : Subgroup (D × P)) (t : P) : Set D := {x | (x, t) ∈ L}

theorem sheet_closed (closed : IsClosed (L : Set (D × P))) (t : P) :
    IsClosed (sheet L t) := by
  have h : Continuous (fun x : D => (x, t)) := continuous_id'.prodMk continuous_const
  exact IsClosed.preimage h closed

variable [Finite P]

theorem project_closed (closed : IsClosed (L : Set (D × P))) :
    IsClosed (Set.image Prod.fst (L : Set (D × P))) := by
  have e : Set.image Prod.fst (L : Set (D × P)) = ⋃ t : P, sheet L t := by
    apply Set.ext
    intro x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨⟨y, t⟩, hy, eq⟩
      change y = x at eq
      subst y
      exact ⟨t, hy⟩
    · rintro ⟨t, ht⟩
      exact ⟨(x, t), ht, rfl⟩
  rw [e]
  exact isClosed_iUnion_of_finite (sheet_closed closed)

end Butson.ConnectedSheet
