module

public import ConductorDescent.Boundary.Moments

/-!
# First moments of lag selections

If a condition on a pair of sites selects the edge x to y, that edge
contributes the position of y minus the position of x. This calculation
takes place in a finite abelian quotient and requires no division.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

open Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G]
  {Q : Type v} [AddCommGroup Q]

/-- The number of selected right-lag edges. -/
@[expose]
noncomputable def edgeCount (R : G → G → Prop) (t : G) : ℕ :=
  (univ.filter fun x => R x (x * t)).card

/-- Sum of the projected sources of all selected edges. -/
@[expose]
noncomputable def outgoing (π : G →* Multiplicative Q) (R : G → G → Prop) : Q :=
  ∑ x, (univ.filter (R x)).card • project π x

/-- Decompose a first moment into target and source contributions. -/
theorem edge_moment (π : G →* Multiplicative Q) (R : G → G → Prop) :
    (∑ t, edgeCount R t • project π t) = outgoing π (flip R) - outgoing π R := by
  have shift (x) : (∑ t : G, if R x (x * t) then project π t else 0) =
      ∑ y, if R x y then project π y - project π x else 0 := by
    have h := Equiv.sum_comp (Equiv.mulLeft x)
      (fun y => if R x y then project π y - project π x else 0)
    simpa using h
  have split (x y : G) : (if R x y then project π y - project π x else 0) =
      (if R x y then project π y else 0) - (if R x y then project π x else 0) := by
    by_cases h : R x y <;> simp [h]
  simp only [outgoing, edgeCount, ← sum_const, sum_filter]
  rw [sum_comm]
  simp only [shift, split, sum_sub_distrib]
  exact congrArg (· - _) sum_comm

end ConductorDescent.Interval
