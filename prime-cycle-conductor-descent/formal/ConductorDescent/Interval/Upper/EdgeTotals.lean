module

public import ConductorDescent.Interval.Upper.EdgeSites

/-!
# An exact relation between the lag bound and the total

A cycle-to-cycle edge supplies at most r products at one lag and
exactly r² in total. A singleton edge supplies at most one at
one lag and exactly r in total.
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

namespace Blocks

variable [Group G] (W : Blocks r A)

theorem lag_le (hk : k ≠ 0) (row : IsRow k A) (ne : z ≠ 1) (t : G) :
    powerCount r z (products t A) ≤
      r * edges W.label z full + edges W.label z single := by
  rw [W.incidence hk row, ← weighted]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases eq : i = j
  · simp [eq, div_self (W.nz j), Ne.symm ne]
  split
  · refine (W.flow_le t i j).trans ?_
    cases i <;> cases j <;> simp [sizeOfBlock, full, single] at eq ⊢
  exact le_rfl

theorem total (hk : k ≠ 0) (row : IsRow k A) (ne : z ≠ 1) :
    ∑ t, powerCount r z (products t A) =
      r * (r * edges W.label z full + edges W.label z single) := by
  simp_rw [W.incidence hk row]
  rw [← weighted, edges, mul_sum]
  simp only [edges]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : i = j
  · simp [eq, div_self (W.nz j), Ne.symm ne]
  by_cases yes : W.label i / W.label j = z
  · simp only [ite_eq_left yes, W.flow_sum]
    cases i <;> cases j <;> simp [sizeOfBlock, full, single] at eq ⊢
  simp [yes]

end Blocks

variable [Group G]

theorem at_identity (hk : k ≠ 0) (row : IsRow k A) (ne : z ≠ 1) :
    powerCount r z (products 1 A) = 0 := by
  rw [products, powerCount_row]
  refine sum_eq_zero (fun i _ => ?_)
  rw [mul_one, star_eq_inv hk (row _), mul_inv_cancel₀ (letter_ne_zero hk (row _)), one_pow]
  exact ite_eq_right (Ne.symm ne)

end ConductorDescent.Interval.Upper
