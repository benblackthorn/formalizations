module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightHighCriterion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

theorem midpoint {N : Keys} (h : N.card = 2) :
    ∃ z d : F, d ≠ 0 ∧ N = move z (dyad d) := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
  let z := 6*(a+b)
  let d := a-z
  have ha : z+d = a := by unfold d; ring
  have hb : z+(-d) = b := by
    unfold d z
    have char11 : (11 : F) = 0 := by decide
    linear_combination (a+b)*char11
  have hd : d ≠ 0 := by
    intro h₀
    rw [h₀,add_zero] at ha
    rw [h₀,neg_zero,add_zero] at hb
    exact hab (ha.symm.trans hb)
  exact ⟨z,d,hd,by rw [move,dyad,Finset.image_insert,Finset.image_singleton,ha,hb]⟩

theorem midpoint_read (z : F) {d : F} (hd : d ≠ 0) :
    (∑ x ∈ move z (dyad d), x) = 2*z := by
  have hin : Function.Injective (fun x : F => z+x) := fun _ _ h => add_left_cancel h
  rw [move,Finset.sum_image hin.injOn,dyad,
    Finset.sum_insert (by simp [apart_neg hd] : d ∉ ({-d} : Keys)),
    Finset.sum_singleton]
  ring

theorem midpoint_unique {z w d e : F} (hd : d ≠ 0) (he : e ≠ 0)
    (h : move z (dyad d) = move w (dyad e)) : z = w ∧ dyad d = dyad e := by
  have h₀ := midpoint_read z hd
  rw [h,midpoint_read w he] at h₀
  have hz := (mul_left_cancel₀ (show (2:F) ≠ 0 by decide) h₀).symm
  subst w
  exact ⟨rfl,move_inj h⟩

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
