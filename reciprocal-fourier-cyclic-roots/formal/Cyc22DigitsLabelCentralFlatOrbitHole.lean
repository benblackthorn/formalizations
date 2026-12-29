module

public import Cyc22DigitsLabelCentralFlatOrbitSigns

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {x t : F}

/-- When the two marks agree, both cosets coincide and the
omitted zero is the only change to the integral difference. -/
theorem reflected_threshold (h : diagonal 0 1 x) :
    stencil reflectedPuncture x = secondThreshold := by
  have hx : Ordinary x := by
    obtain ⟨h₀,h₁⟩ := show (0 : F) ≠ x ∧ (1 : F) ≠ x from by
      have hs := (diagonal_mark x).mp h
      constructor
      · intro e
        subst x
        exact C22Digits.Center.sign_ne (by decide : (0 : F)-1 ≠ 0)
          (hs.symm.trans C22Digits.Center.sign_zero)
      · intro e
        subst x
        rw [sub_self,C22Digits.Center.sign_zero] at hs
        exact C22Digits.Center.sign_ne one_ne_zero hs
    exact ⟨h₀.symm,h₁.symm⟩
  funext i
  have he := reflected_spot hx i
  simp only [notch,(diagonal_mark x).mp h,sub_self] at he
  rw [interior hx,secondThreshold,Pi.add_apply]
  omega

private theorem read_diagonal (hx : Ordinary x) (ht : Ordinary t) (hne : x ≠ t)
    (he : drift reflectedPuncture x = drift reflectedPuncture t) : diagonal 0 1 x := by
  have hx' := reflected_spot hx t
  have ht' := reflected_spot ht t
  rw [sub_self,notch_zero ht.1,notch_zero (sub_ne_zero.mpr ht.2),sub_self] at ht'
  rw [he,ht'] at hx'
  apply (diagonal_mark x).mpr
  apply (notch_same (sub_ne_zero.mpr hne) hx.1 (sub_ne_zero.mpr hx.2)).mp
  exact sub_eq_zero.mp hx'.symm

/-- Repeated levels in the reflected chart are exactly the
merged diagonal. No implication is drawn from moments alone. -/
theorem reflected_eq (hne : x ≠ t) :
    stencil reflectedPuncture x = stencil reflectedPuncture t ↔
      diagonal 0 1 x ∧ diagonal 0 1 t := by
  constructor
  · intro he
    have hx := ordinary_marks reflected_band.vn hne he
    have ht := ordinary_marks reflected_band.vn hne.symm he.symm
    have hd := (interior_eq _ hx ht).mp he
    exact ⟨read_diagonal hx ht hne hd,read_diagonal ht hx hne.symm hd.symm⟩
  · rintro ⟨h,k⟩
    exact (reflected_threshold h).trans (reflected_threshold k).symm

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
