module

public import ConductorDescent.Interval.DoubleSpec
import ConductorDescent.Interval.MomentProduct
import ConductorDescent.Interval.MomentExtra
import ConductorDescent.Interval.MomentSingleton

/-!
# Deriving the equations from the quotient diagram

The first moment eliminates the doubled grade. The
second moments at differences zero, two and three
are independent of its second moment.
-/

public section

namespace ConductorDescent.Interval.Double

universe u v

open Finset Digits Triad Moment

variable {A B : Grid} {D E : Strip}

private theorem pair_formula (u v t a b : K) (eq : t = reflect (u+v)) :
    chi (-1) * (a * bar u) + (chi (-1) * (b * bar v) + t * bar b) =
      t * tr b + reflect u * (a-b) := by
  rw [eq, tr, reflect_add, reflect, reflect]
  ring

private theorem step (u v x : K) :
    chi (-1) * (-x * bar u) + chi (-1) * (x * bar v) = x * reflect (v-u) := by
  rw [reflect_sub, reflect, reflect]
  ring

theorem derive (h : Diagram A B D E shape) :
    Laws (first A 0, second A 0) (first B 0, second B 0)
      (first A 5, second A 5) (first B 5, second B 5)
      (first B 2, second B 2) (first B 1) := by
  obtain ⟨a₂,d₂⟩ := Moment.none (i := 2) h.left (by decide)
  obtain ⟨a₃,d₃⟩ := Moment.none (i := 3) h.left (by decide)
  obtain ⟨a₄,d₄⟩ := Moment.none (i := 4) h.left (by decide)
  have a₆ := (Moment.none (i := 6) h.left (by decide)).1
  obtain ⟨b₃,e₃⟩ := Moment.none (i := 3) h.right (by decide)
  obtain ⟨b₄,e₄⟩ := Moment.none (i := 4) h.right (by decide)
  have b₆ := (Moment.none (i := 6) h.right (by decide)).1
  have x : first A 1 = -first B 1 := by
    have eq := linear_law h 1
    rw [show -(1:Fin 7) = 6 by decide, a₆,b₆,add_zero,map_zero,mul_zero] at eq
    exact eq_neg_of_add_eq_zero_left eq
  have y : first B 2 = reflect (first A 5 + first B 5) := by
    have eq := linear_law h 2
    rw [a₂,zero_add,show -(2:Fin 7) = 5 by decide] at eq
    exact eq
  refine ⟨grade_zero h, y, ?_, ?_, ?_⟩
  · have eq := square_law h 2
    rw [d₂,zero_add,show -(2:Fin 7) = 5 by decide] at eq
    simp only [lag2,a₂,a₃,a₄,a₆,b₃,b₄,b₆,chi_zero,map_zero,zero_mul,mul_zero,zero_add,
      add_zero,one_mul] at eq
    exact eq.trans (pair_formula _ _ _ _ _ y)
  · have eq := square_law h 3
    rw [show -(3:Fin 7) = 4 by decide,d₃,e₃,d₄,e₄,add_zero,map_zero,mul_zero,add_zero] at eq
    simp only [lag3,a₂,a₃,a₄,a₆,b₃,b₄,b₆,x,chi_zero,map_zero,zero_mul,mul_zero,zero_add,
      add_zero,one_mul,← add_assoc,step] at eq
    exact eq.symm
  have eq := square_law h 0
  simp only [lag0,a₂,a₃,a₄,a₆,b₃,b₄,b₆,x,neg_zero,show carry 0 = 1 from chi_zero,
    chi_zero,map_zero,mul_zero,zero_add,add_zero,one_mul] at eq
  simp only [tr, Moment.norm]
  rw [eq, map_neg]
  ring

end ConductorDescent.Interval.Double
