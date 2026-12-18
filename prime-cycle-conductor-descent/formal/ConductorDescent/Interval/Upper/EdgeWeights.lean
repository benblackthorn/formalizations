module

public import ConductorDescent.Interval.Upper.EdgeData

/-!
# Six ordered edges of each kind in one row

Count the edges with a given label ratio. The two weights keep
apart the edges between cycles and those incident to the singleton.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}

/-- Nonnegative weights on ordered pairs of blocks, including the singleton. -/
abbrev Weights := Option (Fin 3) → Option (Fin 3) → ℕ

/-- Weight one when both indices are cycle slots, allowing equal indices. -/
@[expose]
def full : Weights := fun i j => if i.isSome ∧ j.isSome then 1 else 0

/-- An edge with exactly one end at the singleton. -/
@[expose]
def single : Weights := fun i j => if i.isSome = j.isSome then 0 else 1

/-- Sum of the specified weights over ordered slot pairs of ratio z. -/
@[expose]
noncomputable def edges (c : Option (Fin 3) → ℂ) (z : ℂ) (w : Weights) : ℕ :=
  ∑ i, ∑ j, if c i / c j = z then w i j else 0

theorem six (c : Option (Fin 3) → ℂ) (nz : ∀ i, c i ≠ 0) (U : Finset ℂ) (one : 1 ∉ U)
    (w : Weights) (choice : w = full ∨ w = single) :
    ∑ z ∈ U, edges c z w ≤ 6 := by
  unfold edges
  rw [sum_comm]
  have cost : (∑ i, ∑ j, if i = j then 0 else w i j) = 6 := by
    rcases choice with rfl | rfl <;> decide
  rw [← cost]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq]
  by_cases eq : i = j
  · simp [eq, div_self (nz j), one]
  simp only [ite_eq_right eq]
  split <;> omega

theorem weighted (c : Option (Fin 3) → ℂ) (z : ℂ) (r : ℕ) :
    edges c z (fun i j => r * full i j + single i j) =
      r * edges c z full + edges c z single := by
  simp only [edges, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp

end ConductorDescent.Interval.Upper
