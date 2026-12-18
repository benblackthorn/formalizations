module

public import ConductorDescent.Interval.DigitsTests

/-!
# The time moment of a difference column

Expanding one lag and summing over all lags replaces its projected
position by the difference of the two projected endpoints. The
remaining multiplicities are ordinary row counts.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {Q : Type v} [AddCommGroup Q]

/-- Sum of the projected positions carrying a prescribed exponent. -/
@[expose]
def moment (a : G → Fin 49) (p : G → Q) (j : Fin 49) : Q :=
  ∑ x, if a x = j then p x else 0

private theorem terms (a : G → Fin 49) (j : Fin 49) (z : Q) :
    (∑ x, if a x = j then z else 0) = (sites a j).card • z := by
  rw [← sum_filter, sum_const, sites]

variable [Group G]

private theorem expand (a : G → Fin 49) (π : G →* Multiplicative Q) (j : Fin 49) :
    (∑ t, column a t j • (π t).toAdd) =
      ∑ x, ∑ y, if a x - a y = j then (π y).toAdd - (π x).toAdd else 0 := by
  simp only [column, sum_smul, ite_smul, one_smul, zero_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  simp only [Equiv.coe_mulLeft, map_mul,
    show ∀ a b : Multiplicative Q, (a * b).toAdd = a.toAdd + b.toAdd from fun _ _ => rfl,
    add_sub_cancel_left]

theorem lag_moment (a : G → Fin 49) (π : G →* Multiplicative Q) (j : Fin 49) :
    (∑ t, column a t j • (π t).toAdd) =
      (∑ y, (sites a (a y + j)).card • (π y).toAdd) -
      (∑ x, (sites a (a x - j)).card • (π x).toAdd) := by
  rw [expand]
  have step (x y : G) :
      (if a x - a y = j then (π y).toAdd - (π x).toAdd else 0) =
      (if a x = a y + j then (π y).toAdd else 0) -
      (if a y = a x - j then (π x).toAdd else 0) := by
    simp only [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm j, eq_comm (a := a x)]
    split <;> simp
  simp only [step, sum_sub_distrib]
  rw [sum_comm (f := fun x y => if a x = a y + j then (π y).toAdd else 0)]
  simp only [terms]

end ConductorDescent.Interval.Digits
