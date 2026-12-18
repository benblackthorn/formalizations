module

public import ConductorDescent.Interval.CrossSpec
import ConductorDescent.Interval.MomentProduct
import ConductorDescent.Interval.MomentExtra
import ConductorDescent.Interval.MomentSingleton

/-!
# The first three nonzero differences for 0125 and 0134

The opposed pairs in grades two and three express the
borrowed moments as reflections of the original ones.
-/

public section

namespace ConductorDescent.Interval.Cross

universe u v

open Finset Digits Triad Moment

variable {A B : Grid} {D E : Strip}

theorem common (h : Diagram A B D E shape) : first A 1 + first B 1 = 0 := by
  have a := (Moment.none (i := 6) h.left (by decide)).1
  have b := (Moment.none (i := 6) h.right (by decide)).1
  have eq := linear_law h 1
  rwa [show -(1:Fin 7) = 6 by decide,a,b,add_zero,map_zero,mul_zero] at eq

theorem derive (h : Diagram A B D E shape) :
    Laws (first A 0) (first B 0) (first A 1, second A 1 + second B 1)
      (first A 2, second A 2) (first A 5, second A 5)
      (first B 3, second B 3) (first B 4, second B 4) := by
  obtain ⟨a₃,d₃⟩ := Moment.none (i := 3) h.left (by decide)
  obtain ⟨a₄,d₄⟩ := Moment.none (i := 4) h.left (by decide)
  obtain ⟨a₆,d₆⟩ := Moment.none (i := 6) h.left (by decide)
  obtain ⟨b₂,e₂⟩ := Moment.none (i := 2) h.right (by decide)
  obtain ⟨b₅,e₅⟩ := Moment.none (i := 5) h.right (by decide)
  obtain ⟨b₆,e₆⟩ := Moment.none (i := 6) h.right (by decide)
  have x := eq_neg_of_add_eq_zero_right (common h)
  have r : first A 2 = reflect (first A 5) := by
    have eq := linear_law h 2
    rw [show -(2:Fin 7) = 5 by decide,b₂,b₅,add_zero,add_zero] at eq
    exact eq
  have t : first B 3 = reflect (first B 4) := by
    have eq := linear_law h 3
    rw [show -(3:Fin 7) = 4 by decide,a₃,a₄,zero_add,zero_add] at eq
    exact eq
  refine ⟨grade_zero h,?_,?_,?_,?_,?_⟩
  · exact (congrArg reflect r).trans (reflected _ ) |>.symm
  · exact (congrArg reflect t).trans (reflected _ ) |>.symm
  · have eq := square_law h 1
    rw [show -(1:Fin 7) = 6 by decide,d₆,e₆,add_zero,map_zero,mul_zero,add_zero] at eq
    simp only [lag1,a₃,a₄,a₆,b₂,b₅,b₆,x,chi_zero,map_zero,zero_mul,mul_zero,
      zero_add,add_zero,one_mul] at eq
    dsimp only
    rw [eq, map_sub]
    ring
  · have eq := square_law h 2
    rw [show -(2:Fin 7) = 5 by decide,e₂,e₅,add_zero,add_zero] at eq
    simp only [lag2,a₃,a₄,a₆,b₂,b₅,b₆,x,chi_zero,map_zero,zero_mul,mul_zero,
      zero_add,add_zero,one_mul,reflect_left,← r] at eq
    change second A 2 + carry 2 * bar (second A 5) = _
    rw [eq, map_neg, tr]
    ring
  have eq := square_law h 3
  rw [show -(3:Fin 7) = 4 by decide,d₃,d₄,zero_add,zero_add] at eq
  simp only [lag3,a₃,a₄,a₆,b₂,b₅,b₆,x,chi_zero,map_zero,zero_mul,mul_zero,
    zero_add,add_zero,one_mul,reflect_left,← r,← t] at eq
  change second B 3 + carry 3 * bar (second B 4) = _
  rw [eq, map_neg, tr]
  ring

end ConductorDescent.Interval.Cross
