module

public import Cyc22PaleyInterpolate
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- Product of the three ordered differences of the residues. -/
@[expose] def threeVD (t u v : F) : F := (t-u)*(t-v)*(u-v)
/-- Complete homogeneous quadratic in three residues. -/
@[expose] def threeH (t u v : F) : F := t^2+u^2+v^2+t*u+t*v+u*v
/-- Sum of pairwise products of three residues. -/
@[expose] def threeE (t u v : F) : F := t*u+t*v+u*v

/-- Signed power moment minus the signed first moment. -/
@[expose] def shiftedMoment (P N : Keys) (k : ℕ) : F :=
  signSum P N (fun i => i^k-i)

theorem threeVD_ne {t u v : F} (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) :
    threeVD t u v ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr htu) (sub_ne_zero.mpr htv)) (sub_ne_zero.mpr huv)

theorem signSum_mul (P N : Keys) (r : F) (f : F → F) :
    signSum P N (fun i => r * f i) = r * signSum P N f := by
  rw [signSum,signSum,mul_sub,Finset.mul_sum,Finset.mul_sum]

theorem form_three (t u v i : F) :
    stencil (fun x => x^3) t u v i = 3 * threeVD t u v * (i^2-i) := by
  unfold stencil threeVD
  ring

theorem form_four (t u v i : F) :
    stencil (fun x => x^4) t u v i = 4 * threeVD t u v * (t+u+v) * (i^3-i) := by
  unfold stencil threeVD
  ring

theorem sum_three (P N : Keys) (t u v : F) :
    signSum P N (stencil (fun x => x^3) t u v) =
      3 * threeVD t u v * shiftedMoment P N 2 := by
  rw [shiftedMoment,← signSum_mul]
  exact congrArg (signSum P N) (funext (form_three t u v))

theorem sum_four (P N : Keys) (t u v : F) :
    signSum P N (stencil (fun x => x^4) t u v) =
      4 * threeVD t u v * (t+u+v) * shiftedMoment P N 3 := by
  rw [shiftedMoment,← signSum_mul]
  exact congrArg (signSum P N) (funext (form_four t u v))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
