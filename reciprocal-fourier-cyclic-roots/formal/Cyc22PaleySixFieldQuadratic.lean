module

public import Cyc22PaleySixFieldFace
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Range

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem eval_quartic {A : Polynomial F} (h : A.natDegree < 5) (x : F) :
    A.eval x = A.coeff 4*x^4 + A.coeff 3*x^3 + A.coeff 2*x^2 + A.coeff 1*x + A.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' h]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

private theorem same_quadratic {a b c x y : F} (hn : x ≠ y)
    (hx : a*x^2+b*x+c = 0) (hy : a*y^2+b*y+c = 0) : a*(x+y)+b = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination hx-hy

theorem zero_quadratic {a b c x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a*x^2+b*x+c = 0) (hy : a*y^2+b*y+c = 0) (hz : a*z^2+b*z+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hu := same_quadratic hxy hx hy
  have hv := same_quadratic hxz hx hz
  have h : a = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination hu-hv
  rw [h,zero_mul,zero_add] at hu
  rw [h,hu,zero_mul,zero_mul,zero_add,zero_add] at hx
  exact ⟨h,hu,hx⟩

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
