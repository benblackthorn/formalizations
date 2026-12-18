module

public import ConductorDescent.Interval.DigitsColumns

/-!
# Two sums of the five displacement counts
-/

public section

namespace ConductorDescent.Interval.Digits

open Finset

universe u

variable {G : Type u} [Fintype G] [Group G]

theorem column_sum (A : G → Fin 5) (t : G) : (∑ i, column A t i) = Fintype.card G := by
  unfold column
  rw [sum_comm]
  simp

theorem column_moment (A : G → Fin 5) (t : G) :
    (∑ i, column A t i • i) = (0 : Fin 5) := by
  unfold column
  simp only [sum_smul,ite_smul,one_smul,zero_smul]
  rw [sum_comm]
  have m := Equiv.sum_comp (Equiv.mulRight t) A
  simp only [Equiv.coe_mulRight] at m
  simp [sum_sub_distrib,m]

end ConductorDescent.Interval.Digits
