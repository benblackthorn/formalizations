module

public import ConductorDescent.Interval.EchoSame
import ConductorDescent.Interval.MomentProduct
import ConductorDescent.Interval.MomentExtra
import ConductorDescent.Interval.MomentSingleton

/-!
# The equations for two equal grade rows

The first moment in difference one matches opposite
values, and in difference five it relates the common
sum to its reflection. The exact comparison uses two
colour counts before reducing modulo three.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

variable {A B : Grid} {D E : Strip}

theorem common (h : Diagram A B D E shape) : first A 1 + first B 1 = 0 := by
  have a := (Moment.none (i := 6) h.left (by decide)).1
  have b := (Moment.none (i := 6) h.right (by decide)).1
  have eq := linear_law h 1
  rwa [show -(1:Fin 7) = 6 by decide,a,b,add_zero,map_zero,mul_zero] at eq

private theorem formula {r s u v : K} (a b : K) (h : u+v = reflect (r+s)) :
    chi (-1) * (a * bar u) + r * bar a + (chi (-1) * (b * bar v) + s * bar b) =
      (r+s) * tr b + r * bar (a-b) + reflect u * (a-b) := by
  have e : r+s = reflect u + reflect v := by
    rw [← reflect_add, h, reflected]
  rw [reflect_left, reflect_left, tr, map_sub]
  linear_combination -b * e

theorem derive (h : Diagram A B D E shape) :
    Laws (first A 0) (first B 0) (first A 1, second A 1 + second B 1)
      (first A 2, second A 2) (first B 2, second B 2)
      (first A 5, second A 5) (first B 5, second B 5) := by
  obtain ⟨a₃,d₃⟩ := Moment.none (i := 3) h.left (by decide)
  obtain ⟨a₄,d₄⟩ := Moment.none (i := 4) h.left (by decide)
  obtain ⟨a₆,d₆⟩ := Moment.none (i := 6) h.left (by decide)
  obtain ⟨b₃,e₃⟩ := Moment.none (i := 3) h.right (by decide)
  obtain ⟨b₄,e₄⟩ := Moment.none (i := 4) h.right (by decide)
  obtain ⟨b₆,e₆⟩ := Moment.none (i := 6) h.right (by decide)
  have x := eq_neg_of_add_eq_zero_right (common h)
  have l : first A 5 + first B 5 = reflect (first A 2 + first B 2) := by
    have eq := linear_law h 5
    rw [show -(5:Fin 7) = 2 by decide] at eq
    exact eq
  refine ⟨grade_zero h,l,?_,?_,?_,same h x⟩
  · have eq := square_law h 3
    rw [show -(3:Fin 7) = 4 by decide,d₃,e₃,d₄,e₄,add_zero,map_zero,mul_zero,add_zero] at eq
    simp only [lag3,a₃,a₄,a₆,b₃,b₄,b₆,x,chi_zero,map_zero,zero_mul,mul_zero,
      zero_add,add_zero,one_mul,reflect_left] at eq
    dsimp only
    rw [reflect_sub, eq]
    ring
  · have eq := square_law h 1
    rw [show -(1:Fin 7) = 6 by decide,d₆,e₆,add_zero,map_zero,mul_zero,add_zero] at eq
    simp only [lag1,a₃,a₄,a₆,b₃,b₄,b₆,x,chi_zero,map_zero,zero_mul,mul_zero,
      zero_add,add_zero,one_mul] at eq
    dsimp only
    rw [eq,map_sub,map_neg]
    ring
  have eq := square_law h 2
  rw [show -(2:Fin 7) = 5 by decide] at eq
  simp only [lag2,a₃,a₄,a₆,b₃,b₄,b₆,chi_zero,map_zero,zero_mul,mul_zero,
    zero_add,add_zero,one_mul] at eq
  exact eq.trans (formula _ _ l)

end ConductorDescent.Interval.Echo
