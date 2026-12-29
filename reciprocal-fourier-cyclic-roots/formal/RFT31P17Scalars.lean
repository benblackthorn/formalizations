module

public import RFT31P17Bands

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {R : Type} [CommRing R] {ξ ω : R}

theorem fourth (h : ξ ^ 3 = 1) : ξ ^ 4 = ξ := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, h, one_mul]

theorem folded (h : ξ ^ 3 = 1) : (ξ ^ 2) ^ 2 = ξ := by
  rw [← pow_mul]
  exact fourth h

theorem inverse_sum (hh : ξ + ξ ^ 2 = -1) (h : ξ ^ 3 = 1) :
    ξ ^ 2 + (ξ ^ 2) ^ 2 = -1 := by
  rw [folded h, add_comm, hh]

theorem zero_power (hh : ξ + ξ ^ 2 = -1) (h : ξ ^ 3 = 1)
    (hω : ω ^ 26 = 1) (u v : R) : weight ξ ω u v 0 = 1 := by
  rw [weight, ZMod.val_zero, pow_zero, Nat.sub_zero, hω,
    constant_term hh, constant_term (inverse_sum hh h)]
  ring

theorem half_power (hh : ξ + ξ ^ 2 = -1) (h : ξ ^ 3 = 1)
    (hω : ω ^ 13 = -1) (u v : R) : weight ξ ω u v 13 = 27 := by
  change amplitude ξ u (ω ^ 13) * amplitude (ξ ^ 2) v (ω ^ 13) = _
  rw [hω, minus, minus, folded h]
  have hp : ξ * ξ ^ 2 = 1 := by rw [← pow_succ']; exact h
  calc
    _ = 9 * (4 * (ξ * ξ ^ 2) - (ξ + ξ ^ 2) ^ 2) := by ring
    _ = 27 := by rw [hp, hh]; ring

theorem third_scalar {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) : ζ + ζ ^ 2 = -1 := by
  have hn := sub_ne_zero.mpr (hζ.ne_one (by decide : 1 < 3))
  have e : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
    calc
      _ = ζ ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hζ.pow_eq_one
  have hf := (mul_eq_zero.mp e).resolve_left hn
  calc
    _ = (1 + ζ + ζ ^ 2) - 1 := by ring
    _ = -1 := by rw [hf]; ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
