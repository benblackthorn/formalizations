module

public import Cyc22PaleySevenFiveCentered

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

open Polynomial

/-- Polynomial of degree strictly below the size of the base field. -/
abbrev smallPoly (f : ℕ → F) :=
  ∑ i ∈ Finset.range 11, C (f i) * X^i

theorem smallPoly_coeff (f : ℕ → F) (n : ℕ) :
    (smallPoly f).coeff n = if n < 11 then f n else 0 := by
  rw [smallPoly,finsetSum_coeff]
  by_cases h : n < 11
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr h),
      coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one]
    intro i _ hi
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right hi.symm,mul_zero]
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega : n ≠ i),mul_zero]

theorem small_zero (f : ℕ → F) (h : ∀ x : F, ∑ i ∈ Finset.range 11, f i*x^i = 0)
    (i : ℕ) (hi : i ≤ 10) : f i = 0 := by
  have hs : (smallPoly f).natDegree ≤ 10 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [smallPoly_coeff,ite_eq_right (by omega : ¬ j < 11)]
  have hz : smallPoly f = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ ?_ ?_
    · intro x _
      simpa only [smallPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using h x
    rw [Finset.card_univ,ZMod.card]
    omega
  have he := smallPoly_coeff f i
  rw [hz,coeff_zero,ite_eq_left (show i < 11 by omega)] at he
  exact he.symm

/-- Coefficients of the product after X¹¹ is reduced to X.
The two quartics multiply to X⁸ + 2aX⁶ + pX⁵ + qX⁴ +
rX³ + sX² + tX + g, and the remaining cubic has coefficients w,u,v. -/
@[expose] def sweep (a p q r s t g w u v : F) : ℕ → F
  | 0 => v*g
  | 1 => u*g+v*t+1
  | 2 => w*g+u*t+v*s
  | 3 => g+w*t+u*s+v*r
  | 4 => t+w*s+u*r+v*q
  | 5 => s+w*r+u*q+v*p
  | 6 => r+w*q+u*p+v*(2*a)
  | 7 => q+w*p+u*(2*a)
  | 8 => p+w*(2*a)+v
  | 9 => 2*a+u
  | 10 => w
  | _ => 0

set_option maxHeartbeats 750000 in
theorem sweep_zero {a b c d e w u v : F}
    (h : ∀ x : F, (x^4+a*x^2+b*x+c) * (x^4+a*x^2+d*x+e) *
      (x^3+w*x^2+u*x+v) = 0) :
    ∀ i : ℕ, i ≤ 10 →
      sweep a (b+d) (a^2+c+e) (a*(b+d)) (a*(c+e)+b*d) (b*e+c*d) (c*e) w u v i = 0 := by
  apply small_zero
  intro x
  calc
    _ = (x^4+a*x^2+b*x+c) * (x^4+a*x^2+d*x+e) *
          (x^3+w*x^2+u*x+v) - x^11 + x := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,sweep]
      ring
    _ = 0 := by rw [h x,ZMod.pow_card]; ring

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
