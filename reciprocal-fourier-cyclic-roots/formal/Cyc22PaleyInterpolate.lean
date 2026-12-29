module

public import Cyc22PaleyMomentMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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

/-- Difference of the two wave sums at the chosen frequency. -/
@[expose] def signedWave (q : C22ProjectiveRoot) (P N : Keys) (t : F) : ℂ :=
  spectrum (c22ActualCRTPrimeRoot q) P N t

theorem split_stencil (q : C22ProjectiveRoot) (P N : Keys) (t u v : F) :
    signSum P N (stencil (capWave q) t u v) =
      signedWave q P N t * (capWave q u - capWave q v) +
      signedWave q P N u * (capWave q v - capWave q t) +
      signedWave q P N v * (capWave q t - capWave q u) := by
  simp only [signSum,stencil,capWave_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  simp only [signedWave,Legendre.Kary.Signed.C22PrimeNewton.spectrum,capWave]
  ring

/-- The affine coefficients are eliminated over ℂ, before any
integral polynomial is reduced. -/
theorem stencil_zero (q : C22ProjectiveRoot) {P N T : Keys} {a b : ℂ}
    (he : ∀ t ∈ T, signedWave q P N t = a + b * capWave q t)
    {t u v : F} (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T) :
    stencilPoly P N t u v = 0 := by
  apply zero_of_two_values (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
    (stencilPoly_degree P N t u v) _ (stencilPoly_one P N t u v)
  rw [eval_stencil,split_stencil,he t ht,he u hu,he v hv]
  ring

theorem interpolated_moments (q : C22ProjectiveRoot) {P N T : Keys} {a b : ℂ}
    (he : ∀ t ∈ T, signedWave q P N t = a + b * capWave q t)
    {t u v : F} (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T) (k : ℕ) :
    signSum P N (stencil (fun i => i^k) t u v) = 0 :=
  moment_stencil (stencil_zero q he ht hu hv) k

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
