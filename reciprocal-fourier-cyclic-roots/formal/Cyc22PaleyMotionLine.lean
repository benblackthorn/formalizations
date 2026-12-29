module

public import Cyc22PaleyMotionSites
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Colour value multiplied by the signed digit at the displacement. -/
@[expose] def digitAmplitude (q : C22ProjectiveRoot) (k : Bool) (y w : F) : ℂ :=
  colourValue q k false * (signedDigit (y-w) : ℂ)

theorem amplitude_nonzero (q : C22ProjectiveRoot) (k : Bool) {y w : F} (hn : y ≠ w) :
    digitAmplitude q k y w ≠ 0 := by
  refine mul_ne_zero (colour_amplitude_ne q k) ?_
  exact_mod_cast digit_nonzero (y-w) (sub_ne_zero.mpr hn)

variable {q : C22ProjectiveRoot} {X : Keys} {y w : F} {a b c : ℂ} {k : Bool}

theorem normalised_digit_line (hn : y ≠ w) (h : ShiftLine q (colour k) (colour (!k))
    (reflectKeys y Xᶜ) (w-y) a b c) (z : F) (hz : z ∈ missingKeys (pairMotion y w hn) X) :
    OnDigitLine (a * digitAmplitude q k y w) (b * digitAmplitude q k y w) c z := by
  let x := siteAffine (pairMotion y w hn) z
  have hx : x ∉ X := mem_missing.mp hz
  have he := h (y-x) (Finset.mem_image.mpr ⟨x,Finset.mem_compl.mpr hx,rfl⟩)
  have ht : y-x = (y-w)*z := by dsimp only [x]; rw [pair_affine]; ring
  have hu : y-x+(w-y) = (y-w)*(z-1) := by rw [ht]; ring
  rw [hu,ht,wave_scaled,wave_scaled] at he
  simpa only [OnDigitLine,digitAmplitude,mul_assoc] using he

theorem forced_motion (hn : y ≠ w) (hx : X.card = 6) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ShiftLine q (colour k) (colour (!k)) (reflectKeys y Xᶜ) (w-y) a b c) :
    X = oppositeX.image (siteAffine (pairMotion y w hn)) := by
  have hs := amplitude_nonzero q k hn
  exact recover_motion (omitted_line (mul_ne_zero ha hs) (mul_ne_zero hb hs)
    (missing_five _ hx) (normalised_digit_line hn h))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
