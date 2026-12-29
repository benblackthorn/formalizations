module

public import RFT31LastIndices
public import RFT31GraphFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem normal_fourier (hξ : IsPrimitiveRoot ξ conductor) :
    IsPrimitiveRoot (normW ξ) 26 := by
  have h := hξ.pow_of_dvd (by decide : 30 ≠ 0) (by decide)
  change IsPrimitiveRoot (ξ^30) 26 at h
  have h' := h.pow_of_coprime 23 (by decide)
  rw [← pow_mul] at h'
  exact h'

theorem normal_cube (hξ : IsPrimitiveRoot ξ conductor) :
    IsPrimitiveRoot (normU ξ) 3 := by
  have h := hξ.pow_of_dvd (by decide : 260 ≠ 0) (by decide)
  change IsPrimitiveRoot (ξ^260) 3 at h
  have h' := h.pow_of_coprime 2 (by decide)
  rw [← pow_mul] at h'
  exact h'

theorem normal_nonzero (hξ : IsPrimitiveRoot ξ conductor) (a : ℕ) : ξ^a ≠ 0 :=
  pow_ne_zero a (hξ.ne_zero (by decide))

theorem inverse_part (hξ : IsPrimitiveRoot ξ conductor) (a : ℕ) (ha : a < conductor) :
    ξ^(conductor-a) = (ξ^a)⁻¹ := by
  apply mul_left_cancel₀ (normal_nonzero hξ a)
  rw [← pow_add, Nat.add_sub_of_le ha.le, hξ.pow_eq_one, mul_inv_cancel₀ (normal_nonzero hξ a)]

theorem read_key (hξ : IsPrimitiveRoot ξ conductor) (a p : ℕ) (j : Label) :
    ξ ^ key p a j.val = shore p (normU ξ) (ξ^a) j * ξ^a := by
  rw [key, periodic hξ.pow_eq_one, pow_add, pow_mul ξ 520, pow_mul ξ a, shore, original,
    start, height, mul_assoc, zpow_sub₀ (normal_nonzero hξ a), zpow_natCast, zpow_one,
    div_mul_cancel₀ _ (normal_nonzero hξ a)]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
