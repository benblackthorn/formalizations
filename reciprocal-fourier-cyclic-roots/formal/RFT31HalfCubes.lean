module

public import RFT31HalfDigits
public import RFT31PeelCubic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

/-- Complex value of a coefficient pair at the given root. -/
noncomputable abbrev number (u : ℂ) (x : ℤ × ℤ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * u

/-- Half-period coefficients evaluated at the given colour root. -/
noncomputable abbrev slots (p : ℕ) (u : ℂ) (j : ZMod 5) := number u (coeff p j.val)

theorem to_cube (hu : IsPrimitiveRoot u 3) (x : ℤ × ℤ) :
    (number u x)^3 = number u (cube x) := by
  simp only [number, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  linear_combination 3*(x.1 : ℂ)*(x.2 : ℂ)^2 * triangle hu + (x.2 : ℂ)^3 * hu.pow_eq_one

theorem mid_cube (hu : IsPrimitiveRoot u 3) (hp : halfGuard p = true) :
    slots p u 2 = -1 ∧ (slots p u 1)^3 + (slots p u 3)^3 = 0 := by
  rw [halfGuard, Bool.and_eq_true] at hp
  obtain ⟨hc, hw⟩ := hp
  have h0 : coeff p 2 = (-1,0) := beq_iff_eq.mp hc
  rw [Bool.and_eq_true] at hw
  obtain ⟨ha, hb⟩ := hw
  have hi := congrArg (Int.cast : ℤ → ℂ) (beq_iff_eq.mp ha)
  have hj := congrArg (Int.cast : ℤ → ℂ) (beq_iff_eq.mp hb)
  rw [Int.cast_add, Int.cast_zero] at hi hj
  constructor
  · change number u (coeff p 2) = -1
    rw [h0]
    norm_num [number]
  · change (number u (coeff p 1))^3 + (number u (coeff p 3))^3 = 0
    rw [to_cube hu, to_cube hu, number, number]
    linear_combination hi + u * hj

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
