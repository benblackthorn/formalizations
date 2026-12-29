module

public import RFT31FaceSamples
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Displayed

variable {z₆ ζ : ℂ}

/-- Read the two integral coordinates without unfolding the other module's hom. -/
theorem read_pair (h₆ : IsPrimitiveRoot z₆ 6) (x y : ℤ) :
    evaluate z₆ (x,y) = (x : ℂ) + (y : ℂ) * z₆ := by
  have decomp : (x,y) = x • bin 0 + y • bin 1 := by
    change (x,y) = (x • (1 : ℤ) + y • (0 : ℤ), x • (0 : ℤ) + y • (1 : ℤ))
    simp
  rw [decomp, map_add, map_zsmul, map_zsmul,
    atBin h₆ (by decide : 0 < 6), atBin h₆ (by decide : 1 < 6)]
  simp [zsmul_eq_mul]

private theorem at_zero (h₆ : IsPrimitiveRoot z₆ 6) (p : ℤ × ℤ)
    (h : evaluate z₆ p = 0) : p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [read_pair h₆] at h
  have hc : (x : ℂ)^2 + (x : ℂ) * (y : ℂ) + (y : ℂ)^2 = 0 := by
    calc
      _ = ((x : ℂ) + (y : ℂ) * z₆) * ((x : ℂ) + (y : ℂ) * (1 - z₆)) +
          (y : ℂ)^2 * (z₆^2 - z₆ + 1) := by ring
      _ = 0 := by rw [h, Displayed.square h₆]; ring
  have hz : x^2 + x*y + y^2 = 0 := by exact_mod_cast hc
  have hn : (2*x + y)^2 + 3*y^2 = 0 := by
    calc
      _ = 4 * (x^2 + x*y + y^2) := by ring
      _ = 0 := by rw [hz, mul_zero]
  have hy2 : y^2 = 0 := by
    have h₁ := sq_nonneg (2*x + y)
    have h₂ := sq_nonneg y
    omega
  have hy : y = 0 := by simpa only [pow_two, mul_eq_zero, or_self] using hy2
  have hx2 : x^2 = 0 := by simpa [hy] using hz
  have hx : x = 0 := by simpa only [pow_two, mul_eq_zero, or_self] using hx2
  subst x
  subst y
  rfl

/-- One primitive sixth root reflects equality of signed coefficient pairs. -/
theorem reflects (h₆ : IsPrimitiveRoot z₆ 6) :
    Function.Injective (evaluate z₆) := by
  intro p q he
  apply sub_eq_zero.mp
  apply at_zero h₆
  rw [map_sub, he, sub_self]

/-- A complex paired lag identity on the two original signed shores suffices.
The inventory and target representatives play no role here. -/
theorem of_lags (hζ : IsPrimitiveRoot ζ 60) (X : Digits)
    (data : ∀ (a : Fin 6) (h : Time), h ≠ 0 →
      CongruenceTorus.lag (Further.signed (raw ζ X) false ((ζ ^ 10) ^ a.val)) h +
      CongruenceTorus.lag (Further.signed (raw ζ X) true ((ζ ^ 10) ^ a.val)) h = -2) :
    Displayed.samples X := by
  have h₆ : IsPrimitiveRoot (ζ ^ 10) 6 :=
    hζ.pow_of_dvd (p := 10) (by decide) (by decide)
  intro a h hh
  apply reflects h₆
  rw [map_add, atLag hζ X a false h, atLag hζ X a true h, data a h hh, read_pair h₆]
  norm_num

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs
