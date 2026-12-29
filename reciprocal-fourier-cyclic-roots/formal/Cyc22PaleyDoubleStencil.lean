module

public import Cyc22PaleyDoubleAffine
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

/-- Difference between the three-point expression and its shifted evaluation. -/
@[expose] def gapStencil {R : Type*} [AddCommGroup R] (f : F → R)
    (t u v c d i : F) : R :=
  stencil f t u v i - stencil (fun x => f (x+(i-c)*d)) t u v i

theorem gap_translation (q : C22ProjectiveRoot) (t u v c d i : F) :
    stencil (fun x => capWave q (x+(i-c)*d)) t u v i =
    capWave q (-((1+c)*d)) * stencil (capWave q) (t+d) (u+d) (v+d) i := by
  have he (a b : F) : capWave q (i*a+b+(i-c)*d) =
      capWave q (-((1+c)*d)) * capWave q (i*(a+d)+(b+d)) := by
    rw [← capWave_add,show i*a+b+(i-c)*d = -((1+c)*d)+(i*(a+d)+(b+d)) by ring]
  simp only [stencil,he]
  ring

private theorem translated_sum (q : C22ProjectiveRoot) (P N : Keys) (t u v c d : F) :
    signSum P N (gapStencil (capWave q) t u v c d) =
      signSum P N (stencil (capWave q) t u v) -
        capWave q (-((1+c)*d)) *
          signSum P N (stencil (capWave q) (t+d) (u+d) (v+d)) := by
  simp only [signSum,gapStencil,gap_translation,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem gap_evaluation (q : C22ProjectiveRoot) (P N : Keys) (t u v c d : F) :
    signSum P N (gapStencil (capWave q) t u v c d) =
      gapWave q P N c d t * (capWave q u - capWave q v) +
      gapWave q P N c d u * (capWave q v - capWave q t) +
      gapWave q P N c d v * (capWave q t - capWave q u) := by
  have he : capWave q (-(c*d)) = capWave q (-((1+c)*d)) * capWave q d := by
    rw [← capWave_add,show -((1+c)*d)+d = -(c*d) by ring]
  rw [translated_sum,split_stencil,split_stencil]
  simp only [gapWave,he,capWave_add]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
