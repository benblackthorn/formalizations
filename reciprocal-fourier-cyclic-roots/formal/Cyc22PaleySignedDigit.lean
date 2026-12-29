module

public import Cyc22PaleyPairedLine
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Integer signs keep the three possible ordinates distinct before
the final cast. In particular the origin is not a square here. -/
@[expose] def signedDigit (z : F) : ℤ :=
  if z = 0 then 0 else if z ∈ colour false then 1 else -1

theorem digit_mul : ∀ z w : F, signedDigit (z*w) = signedDigit z * signedDigit w := by
  decide

theorem digit_nonzero : ∀ z : F, z ≠ 0 → signedDigit z ≠ 0 := by decide

theorem colour_digit : ∀ c, ∀ z ∈ colour c, signedDigit z = if c then -1 else 1 := by
  decide

private theorem wave_zeroth (q : C22ProjectiveRoot) (c : Bool) :
    signedWave q (colour c) (colour (!c)) 0 = 0 := by
  simp [signedWave,Legendre.Kary.Signed.C22PrimeNewton.spectrum,colour_card]

theorem colour_amplitude_ne (q : C22ProjectiveRoot) (c : Bool) : colourValue q c false ≠ 0 := by
  intro h
  exact colour_nz false ((spectrum_eq_iff q c false 0).mp ((wave_zeroth q c).trans h.symm))

theorem wave_digit (q : C22ProjectiveRoot) (c : Bool) (z : F) :
    signedWave q (colour c) (colour (!c)) z =
      colourValue q c false * (signedDigit z : ℂ) := by
  by_cases hz : z = 0
  · rw [hz,wave_zeroth,show signedDigit 0 = 0 by decide,Int.cast_zero,mul_zero]
  obtain ⟨b,hb⟩ := colour_cover z hz
  rw [signedWave,(spectrum_eq_iff q c b z).mpr hb,colour_digit b z hb]
  cases b <;> cases c <;> simp [colourValue]

theorem wave_scaled (q : C22ProjectiveRoot) (c : Bool) (a z : F) :
    signedWave q (colour c) (colour (!c)) (a*z) =
      (colourValue q c false * (signedDigit a : ℂ)) * (signedDigit z : ℂ) := by
  rw [wave_digit,digit_mul,Int.cast_mul,mul_assoc]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
