module

import RFT31Mod60Phase
public import RFT31OriginalSixProfile
public import RFT31FurtherDigits

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

/-- The three physical heights. The wrap at colour eleven and
height one has weight twelve, not zero before reduction. -/
abbrev reads (d : ℕ) (h β : ℤ) (w : ℕ) (v : ℤ) : Prop :=
  h = v ∧ ((v = 0 ∧ (β = 0 ∨ β = -1) ∧ w = 2*d) ∨
    (v = -1 ∧ β = -1 ∧ w = 2*d+1) ∨
    (v = 1 ∧ β = 0 ∧ (w+1 = 2*d ∨ w+1 = 12+2*d)))

/-- Each closed clause compares the 26 original time sites only. -/
theorem digits_at (i : Fin 6) (b : Bool) : ∀ j : Label,
    reads ((SixInputs.X i).color b (index.symm j)) ((SixInputs.X i).height b (index.symm j))
      ((SixInputs.X i).base b) ((six i b).colour j) ((six i b).height j) := by
  fin_cases i <;> cases b <;> decide

/-- Parameter at height minus one and one otherwise. -/
def centerValue (β : ℤ) (t : ℂ) : ℂ := if β = -1 then t else 1

theorem center_ne (β : ℤ) {t : ℂ} (nt : t ≠ 0) : centerValue β t ≠ 0 := by
  unfold centerValue
  split
  · exact nt
  · exact one_ne_zero

theorem digit_eq {d w : ℕ} {h β v : ℤ} (hd : reads d h β w v)
    {q t : ℂ} (hq : IsPrimitiveRoot q 12) (nt : t ≠ 0) :
    (q^2)^d * t^((h-β).toNat) = centerValue β t * (q^w * (q*t)^v) := by
  obtain ⟨hv,hc⟩ := hd
  subst h
  rw [← pow_mul]
  rcases hc with ⟨rfl,hb,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hw⟩
  · rcases hb with rfl | rfl
    · change q^(2*d)*t^0 = 1*(q^(2*d)*(q*t)^(0 : ℤ))
      rw [pow_zero,zpow_zero,one_mul]
    · change q^(2*d)*t^1 = t*(q^(2*d)*(q*t)^(0 : ℤ))
      rw [pow_one,zpow_zero,mul_one,mul_comm]
  · change q^(2*d)*t^0 = t*(q^(2*d+1)*(q*t)^(-1 : ℤ))
    rw [pow_succ q (2*d),zpow_neg_one]
    linear_combination -(q^(2*d))*mul_inv_cancel₀ (mul_ne_zero (hq.ne_zero (by decide)) nt)
  · have e : q^w*q=q^(2*d) := by
      rw [← pow_succ]
      rcases hw with a|a
      · rw [a]
      · rw [a,pow_add,hq.pow_eq_one,one_mul]
    change q^(2*d)*t^1 = 1*(q^w*(q*t)^(1 : ℤ))
    rw [zpow_one]
    linear_combination -t*e

open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60 renaming twelfth → twelve

/-- X stores sixth-root colour at t. The corresponding literal
twelfth-root parameter is q*t, not t. -/
theorem plain_at {ζ t : ℂ} (hζ : IsPrimitiveRoot ζ 60) (nt : t ≠ 0)
    (i : Fin 6) (b : Bool) (j : ZMod 26) :
    ThreePower.Circle.Further.plain (Mod60.raw ζ (SixInputs.X i)) b t j =
      centerValue ((SixInputs.X i).base b) t *
        letter (six i b) (ζ^5) (ζ^5*t) (index j) := by
  have h := digits_at i b (index j)
  rw [index.symm_apply_apply] at h
  change (ζ^10)^((SixInputs.X i).color b j) *
    t^(((SixInputs.X i).height b j - (SixInputs.X i).base b).toNat) = _
  rw [show ζ^10=(ζ^5)^2 from pow_mul ζ 5 2]
  exact digit_eq h (twelve hζ) nt

end RFT31.OriginalSix.Pilot.FaceBridge
