module

public import Cyc22DigitsLabelCentralFlatOrbitSpots

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign sign_neg alternatives)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {x t : F}

theorem notch_same {i x t : F} (hi : i ≠ 0) (hx : x ≠ 0) (ht : t ≠ 0) :
    notch i x = notch i t ↔ sign x = sign t := by
  classical
  rcases alternatives hi with a|a <;>
    rcases alternatives hx with b|b <;>
    rcases alternatives ht with c|c <;> simp only [notch,a,b,c] <;> norm_num

theorem interior_eq (C : Keys) (hx : Ordinary x) (ht : Ordinary t) :
    stencil C x = stencil C t ↔ drift C x = drift C t := by
  constructor
  · intro he
    funext i
    have h := congrFun he i
    rw [interior hx,interior ht] at h
    exact mul_left_cancel₀ (by decide : (-2 : ℤ) ≠ 0) h
  · intro he
    funext i
    rw [interior hx,interior ht,he]

theorem origin_mark (x t : F) :
    hit x 0 = hit t 0 ↔ sign x = sign t := by
  rw [hit,C22Digits.Center.tone,C22Digits.Center.tone,zero_sub,zero_sub,sign_neg,sign_neg,neg_inj]

theorem unit_mark (x t : F) :
    hit x 1 = hit t 1 ↔ sign (x-1) = sign (t-1) := by
  rw [hit,C22Digits.Center.tone,C22Digits.Center.tone,← neg_sub x,← neg_sub t,sign_neg,
      sign_neg,neg_inj]

theorem diagonal_mark (x : F) : diagonal 0 1 x ↔ sign x = sign (x-1) := by
  rw [diagonal,hit,C22Digits.Center.tone,C22Digits.Center.tone,zero_sub,← neg_sub x 1,
      sign_neg,sign_neg,neg_inj]

/-- Agreement of the signs read at zero and one. -/
abbrev matched (x t : F) := hit x 0 = hit t 0 ∧ hit x 1 = hit t 1

/-- For the punctured square coset the two end coefficients
recover the two ordered marks independently. -/
theorem punctured_eq (hx : Ordinary x) (ht : Ordinary t) :
    stencil punctured x = stencil punctured t ↔ matched x t := by
  have hx' := sub_ne_zero.mpr hx.2
  have ht' := sub_ne_zero.mpr ht.2
  rw [interior_eq _ hx ht,matched,origin_mark,unit_mark]
  constructor
  · intro he
    have h₁ := congrFun he 1
    have h₀ := congrFun he 0
    rw [puncture_spot hx,puncture_spot ht,sub_self,notch_zero hx',notch_zero ht',
      sub_zero,sub_zero] at h₁
    rw [puncture_spot hx,puncture_spot ht,notch_zero hx.1,notch_zero ht.1,
      zero_sub,zero_sub,zero_sub,neg_inj] at h₀
    exact ⟨(notch_same one_ne_zero hx.1 ht.1).mp h₁,
      (notch_same (neg_ne_zero.mpr one_ne_zero) hx' ht').mp h₀⟩
  · rintro ⟨h₁,h₂⟩
    funext i
    rw [puncture_spot hx,puncture_spot ht]
    simp only [notch,h₁,h₂]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
