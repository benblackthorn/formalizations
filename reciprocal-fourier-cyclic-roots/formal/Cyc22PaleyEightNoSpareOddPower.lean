module

public import Cyc22PaleyEightNoSpareDoubling

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {a b c : F} {y : CentralFold.TripleJets.Labels}

theorem not_even (hy : Clean y) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : Coupled q (minor q y a b c) 0) : False := by
  obtain ⟨v,⟨r,hr,hm⟩,h⟩ := w.gap
  have e : priceAt q 1 (orbit y a b c) = priceAt q 1 (multiple 2 r) := by
    rw [sub_zero] at h
    rw [price_multiple,hr]
    simpa only [minor,Int.cast_ofNat] using h
  have k : orbit y a b c = multiple 2 r := by
    refine (price_exact q (by decide : (1:F) ≠ 0) ?_).mp e
    rw [orbit_mass,mass_multiple,hm,mul_zero]
  have u := congrArg (pairWith (selectPositive y a b c)) k
  rw [multiple_at,odd_minor hy hab hac hbc] at u
  norm_num only [Int.cast_ofNat] at u
  omega

/-- The exponent eight is exactly the number of retained keys.
Three doublings are enough: no formal division modulo two. -/
theorem odd_eight (hy : Clean y) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Coupled q ((11*minor q y a b c)^8) 0) : False := by
  let x := 11*minor q y a b c
  have h₂ := (scale_odd (integral_minor q y a b c)).square.trans (twice_minor q y a b c)
  have h₄ := h₂.square.trans (twice_minor q (doubleSites y) a b c)
  have h₈ := h₄.square.trans (twice_minor q (doubleSites (doubleSites y)) a b c)
  rw [show (11*minor q y a b c)^8 = ((x^2)^2)^2 by dsimp [x]; ring] at h
  exact not_even (twice_clean (twice_clean (twice_clean hy))) hab hac hbc
    (h₈.symm.trans h)

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
