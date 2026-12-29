module

public import Cyc22PaleyTwoProbe
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits.Center
  renaming localKey → twoCoord

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem normalized_half (q : C22ProjectiveRoot) {h k : F} (hn : h ≠ k)
    (E : Keys) (s : F) :
    (∑ i ∈ normalKeys h k E, capWave q (i*(s*(k-h)))) =
      ∑ j ∈ recentre h E, capWave q (j*s) := by
  have hi : Function.Injective (fun x : F => x-h) := by
    intro x y e
    simpa only [sub_add_cancel] using congrArg (fun z => z+h) e
  rw [normalKeys,recentre,Finset.sum_image (twoCoord_inj hn).injOn,
    Finset.sum_image hi.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twoCoord,mul_comm s (k-h),← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr hn.symm)]

theorem normalized_wave (q : C22ProjectiveRoot) {h k : F} (hn : h ≠ k)
    (C D : Keys) (s : F) :
    signedWave q (normalKeys h k C) (normalKeys h k D) (s*(k-h)) =
    signedWave q (recentre h C) (recentre h D) s := by
  exact congrArg₂ (fun a b : ℂ => a-b) (normalized_half q hn C s) (normalized_half q hn D s)

theorem normalized_phase (q : C22ProjectiveRoot) (h k x y : F) :
    capWave q ((h-k)*x) =
      capWave q (-((k-h)*y)) * capWave q ((y-x)*(k-h)) := by
  rw [← capWave_add,show -((k-h)*y) + (y-x)*(k-h) = (h-k)*x by ring]

theorem affine_div {a b c z t : ℂ} (hc : c ≠ 0)
    (he : c*z = a + b*t) : z = a/c + b/c*t := by
  rw [div_mul_eq_mul_div,← add_div,eq_div_iff hc,mul_comm z c]
  exact he

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
