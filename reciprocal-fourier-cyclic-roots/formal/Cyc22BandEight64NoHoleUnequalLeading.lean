module

public import Cyc22BandEight64NoHoleUnequalQuartics
import Mathlib.Tactic.LinearCombination

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

theorem monic_compare (a b c A B C₀ s t u v : F₁₁) (D : F₁₁[X])
    (small : D.natDegree ≤ 1)
    (nz : s = 0 → t = 0 → u = 0 → v = 0 → False)
    (eq : D =
      (X^4-X^3 + C A*X^2 + C B*X + C C₀) * (C u*X+C v) -
      (X^4 + C a*X^2 + C b*X + C c) * (C s*X+C t)) :
    b - B - a - (a-A)^2 = 0 := by
  have expn : D = C (u-s)*X^5 + C (v-u-t)*X^4 + C (u*A-v-s*a)*X^3 +
      C (u*B+v*A-s*b-t*a)*X^2 + C (u*C₀+v*B-s*c-t*b)*X + C (v*C₀-t*c) := by
    rw [eq]
    simp only [map_add,map_sub,map_mul]
    ring
  have read (k : ℕ) (hk : 1 < k) := (congrArg (fun p : F₁₁[X] => p.coeff k)
    expn).symm.trans (coeff_eq_zero_of_natDegree_lt (small.trans_lt hk))
  have hu : u = s := sub_eq_zero.mp (by
    simpa [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,-map_sub,-map_mul,-map_add]
      using read 5 (by decide))
  subst u
  have ht : v-s = t := sub_eq_zero.mp (by
    simpa [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,-map_sub,-map_mul,-map_add]
      using read 4 (by decide))
  have hv : s*A-v-s*a = 0 := by
    simpa [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,-map_sub,-map_mul,-map_add]
      using read 3 (by decide)
  have h2 : s*B+v*A-s*b-t*a = 0 := by
    simpa [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,-map_sub,-map_mul,-map_add]
      using read 2 (by decide)
  have hs : s ≠ 0 := by
    intro h
    have v0 : v = 0 := by simpa [h] using hv
    exact nz h (by rw [← ht,v0,h,sub_self]) h v0
  apply mul_left_cancel₀ hs
  linear_combination -h2 + a * ht + (a-A) * hv

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
