module

public import Cyc22DigitsLabelCentralFlatJetPinC
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open C22Digits.Center (scale sign_zero)

/-- Driven signal using the tone selected by the two hole marks. -/
abbrev impulse (h t : F) (τ : ℂ) (M : Signal) :=
  drive (tone (choiceAt h t)) h h τ M

/-- Major signal synthesized from the impulse at the hole. -/
abbrev holeA (q : C22ProjectiveRoot) (h t : F) (τ : ℂ) (y : Labels) (z : Vec ℂ) :=
  synth q (impulse h t τ (train q h y z))

/-- Scale attached to the sign selected by the two marks. -/
abbrev lamp (q : C22ProjectiveRoot) (h t : F) :=
  scale q (tone (choiceAt h t))

/-- At h only the correction survives; at t both channels
must vanish. Neither mark can be inferred from the other. -/
structure Hollow (q : C22ProjectiveRoot) (h t : F) (y : Labels)
    (T : Keys) (z : Vec ℂ) (τ : ℂ) : Prop where
  ne : z ≠ 0
  twin : act (wave q y (t-h)) z = 0
  off : ∀ x ∈ T, lamp q h t * act (point y x) z + τ = 0

variable {q : C22ProjectiveRoot} {h t x : F}
  {y : Labels} {T : Keys} {A B : Signal}

theorem impulse_here (h t : F) (τ : ℂ) (M : Signal) : impulse h t τ M h = τ := by
  rw [impulse,drive,sub_self,sign_zero,mul_zero,zero_mul,ite_eq_left rfl,zero_add]

theorem impulse_away (t : F) (τ : ℂ) (M : Signal) (hx : x ≠ h) :
    impulse h t τ M x = target (tone (choiceAt h t)) h M x := by
  rw [impulse,drive,target,ite_eq_right hx,ite_eq_right hx,add_zero,sub_zero]

theorem impulse_neg (τ : ℂ) (M : Signal) (hx : x ∈ fullSet h t) :
    impulse h t τ M x = M x := by
  have hh : x ≠ h := fun e => cut_center h t (e ▸ hx)
  rw [impulse_away t τ M hh,target_negative (palette_sound h (choiceAt h t)) _ hx]

theorem impulse_pos (τ : ℂ) (M : Signal) (hx : x ∉ fullSet h t) (hh : x ≠ h) :
    impulse h t τ M x = -M x := by
  rw [impulse_away t τ M hh,
    target_positive (palette_sound h (choiceAt h t)) _ (Finset.mem_compl.mpr hx)]

theorem impulse_value (q : C22ProjectiveRoot) (h t : F) (τ : ℂ)
    (y : Labels) (z : Vec ℂ) (x : F) :
    holeA q h t τ y z x * capWave q (h*x) = lamp q h t * act (point y x) z + τ := by
  rw [holeA,impulse,drive_value,beacon,sub_self,zero_mul,capWave_zero,mul_one]

/-- Channel conditions for the triple and the punctured marked column. -/
abbrev HoleChannels (q : C22ProjectiveRoot) (h t : F)
    (y : Labels) (T : Keys) (A B : Signal) :=
  ChannelsAt q Tᶜ (Sites y) (bright h (cutSet h t)) (dark t (cutSet h t)) A B

theorem hole_equations (hne : h ≠ t) (w : HoleChannels q h t y T A B) :
    impulse h t (ft q A h) (ft q B) = ft q A := by
  funext r
  by_cases hr : r = h
  · rw [hr,impulse_here]
  by_cases he : r ∈ fullSet h t
  · have hd : r ∈ dark t (cutSet h t) := by rw [dark,cut_restore hne]; exact he
    have hm := w.minus r hd
    rw [ft_sub,Pi.sub_apply,sub_eq_zero] at hm
    rw [impulse_neg _ _ he,hm]
  · have hb : r ∈ bright h (cutSet h t) := Finset.mem_compl.mpr (fun e =>
      (Finset.mem_insert.mp e).elim hr (fun hy => he (Finset.mem_erase.mp hy).2))
    have hp := w.plus r hb
    rw [ft_add,Pi.add_apply] at hp
    exact (impulse_pos _ _ he hr).trans (eq_neg_of_add_eq_zero_left hp).symm

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
