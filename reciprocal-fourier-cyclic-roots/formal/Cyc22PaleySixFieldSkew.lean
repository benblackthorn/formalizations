module

import Cyc22DigitsLabelCentralFlatFifth
public import Cyc22PaleySixFieldLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem x_sum (k : F) {l : F} (hl : l ≠ 0) (f : F → F) :
    (∑ x ∈ X k l, f x) = f k + (f (k+4*l) + f (k+5*l)) := by
  have hi := affine_inj k hl
  have ha : k+0*l ≠ k+4*l := fun h => (show (0:F) ≠ 4 by decide) (hi h)
  have hb : k+0*l ≠ k+5*l := fun h => (show (0:F) ≠ 5 by decide) (hi h)
  have hc : k+4*l ≠ k+5*l := fun h => (show (4:F) ≠ 5 by decide) (hi h)
  simp only [zero_mul,add_zero] at ha hb
  have he : k ∉ ({k+4*l,k+5*l} : Keys) := by simp [ha,hb]
  have ho : k+4*l ∉ ({k+5*l} : Keys) := fun h => hc (Finset.mem_singleton.mp h)
  rw [X,Finset.sum_insert he,Finset.sum_insert ho,Finset.sum_singleton]

theorem x_first (k : F) {l : F} (hl : l ≠ 0) :
    (∑ x ∈ X k l, x) = 3*(k+3*l) := by
  rw [x_sum k hl (fun x => x)]
  ring

theorem x_third (k : F) {l : F} (hl : l ≠ 0) :
    (∑ x ∈ X k l, (x-(k+3*l))^3) = -18*l^3 := by
  rw [x_sum k hl (fun x => (x-(k+3*l))^3)]
  ring

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → cube_back

/-- The mean fixes the translation. The centred third moment
distinguishes the two possible parity assignments, without quotienting. -/
theorem x_unique {k l p d : F} (hl : l ≠ 0) (hd : d ≠ 0) (hs : X k l = X p d) :
    k = p ∧ l = d := by
  have hw := x_first k hl
  rw [hs,x_first p hd] at hw
  have hc := mul_left_cancel₀ (show (3:F) ≠ 0 by decide) hw
  have h := x_third p hd
  rw [hc,← hs,x_third k hl] at h
  have hv := mul_left_cancel₀ (show (-18:F) ≠ 0 by decide) h
  have he : l = d := by rw [← cube_back l,hv,cube_back]
  rw [he] at hc
  exact ⟨(add_right_cancel hc).symm,he⟩

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
