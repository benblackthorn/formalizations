module

public import Cyc22DigitsLabelCentralFlatAnchor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem puncture_restored : insert (1 : F) punctured = squares11 :=
  Finset.insert_erase one_square

theorem reflection_restored : insert (0 : F) reflectedPuncture = reflected squares11 := by
  have h := congrArg reflected puncture_restored
  simpa only [reflected,Finset.image_insert,sub_self] using h

theorem puncture_drift (x : F) : drift squares11 x = drift punctured x := by
  rw [← puncture_restored,drift,Finset.sum_insert punctured_band.un,one_mul,one_mul,
    show 1+(x-1) = x by ring,sub_self,zero_add]; rfl

theorem reflected_drift (x : F) :
    drift (reflected squares11) x = blankThreshold + drift reflectedPuncture x := by
  rw [← reflection_restored,drift,Finset.sum_insert reflected_band.vn,zero_mul,zero_mul,
    add_zero]; rfl

variable {x : F}

theorem puncture_spot (hx : Ordinary x) (i : F) :
    drift punctured x i = notch i x - notch (i-1) (x-1) := by
  have h (a : F) : spot (1+a*(x-1)) i = spot (a*(x-1)) (i-1) := by
    have he : 1 + a*(x-1) = i ↔ a*(x-1) = i-1 := by
      rw [add_comm,eq_sub_iff_add_eq]
    simp only [spot,he]
  rw [← puncture_drift,drift_value,Finset.sum_sub_distrib,notch_sum hx.1]
  simp only [h,notch_sum (sub_ne_zero.mpr hx.2)]

theorem reflected_spot (hx : Ordinary x) (i : F) :
    blankThreshold i + drift reflectedPuncture x i = notch (x-i) x - notch (x-i) (x-1) := by
  change (blankThreshold + drift reflectedPuncture x) i = _
  rw [← reflected_drift,drift_value,reflected,Finset.sum_image reflected_inj.injOn]
  have hsub (w : F) : x-w = i ↔ w = x-i :=
    ⟨fun he => by rw [← he,sub_sub_cancel],fun he => by rw [he,sub_sub_cancel]⟩
  have h (a : F) : spot ((1-a)*x) i = spot (a*x) (x-i) := by
    have he : (1-a)*x = i ↔ a*x = x-i := by
      rw [sub_mul,one_mul,hsub]
    simp only [spot,he]
  have k (a : F) : spot (1+(1-a)*(x-1)) i = spot (a*(x-1)) (x-i) := by
    have he : 1+(1-a)*(x-1) = i ↔ a*(x-1) = x-i := by
      rw [show 1+(1-a)*(x-1) = x-a*(x-1) by ring,hsub]
    simp only [spot,he]
  simp only [h,k,Finset.sum_sub_distrib,notch_sum hx.1,notch_sum (sub_ne_zero.mpr hx.2)]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
