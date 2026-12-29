module

public import Cyc22PaleyThreeFactors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

theorem form_five (t u v i : F) :
    stencil (fun x => x^5) t u v i =
      5 * threeVD t u v * threeH t u v * (i^4-i) +
      10 * threeVD t u v * threeE t u v * ((i^3-i)-(i^2-i)) := by
  unfold stencil threeVD threeH threeE
  ring

theorem signSum_add (P N : Keys) (f g : F → F) :
    signSum P N (fun i => f i + g i) = signSum P N f + signSum P N g := by
  simp only [signSum,Finset.sum_add_distrib]
  ring

private theorem signSum_sub (P N : Keys) (f g : F → F) :
    signSum P N (fun i => f i - g i) = signSum P N f - signSum P N g := by
  simp only [signSum,Finset.sum_sub_distrib]
  ring

theorem sum_five (P N : Keys) (t u v : F) :
    signSum P N (stencil (fun x => x^5) t u v) =
      5 * threeVD t u v * threeH t u v * shiftedMoment P N 4 +
      10 * threeVD t u v * threeE t u v * (shiftedMoment P N 3 - shiftedMoment P N 2) := by
  unfold shiftedMoment
  rw [← signSum_sub,← signSum_mul,← signSum_mul,← signSum_add]
  exact congrArg (signSum P N) (funext (form_five t u v))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
