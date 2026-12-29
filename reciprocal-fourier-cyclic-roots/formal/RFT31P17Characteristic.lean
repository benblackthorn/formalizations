module

public import RFT31P17Scalars

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {R : Type} [CommRing R]

theorem collapse [IsDomain R] [CharP R 13] {ω : R} (hω : ω ^ 13 = -1) : ω = -1 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  by_contra hn
  have hz : (ω - (-1)) ^ 13 = 0 := by
    change frobenius R 13 (ω - (-1)) = 0
    rw [map_sub, map_neg, map_one]
    exact sub_eq_zero.mpr hω
  exact pow_ne_zero 13 (sub_ne_zero.mpr hn) hz

theorem periodic_sign (n : ℕ) : (-1 : R) ^ n = (-1 : R) ^ (n % 2) := by
  have h := congrArg (fun i : ℕ => (-1 : R) ^ i) (Nat.mod_add_div n 2)
  have hs : (-1 : R) ^ 2 = 1 := by ring
  simpa only [pow_add, pow_mul, hs, one_pow, mul_one] using h.symm

/-- The original 26 labels still count separately after 13-primary collapse. -/
theorem thirteen_residue [IsDomain R] [CharP R 13] {ξ ω : R}
    (hh : ξ + ξ ^ 2 = -1) (hx : ξ ^ 3 = 1) (hw : ω ^ 13 = -1) (u v : R)
    (k : Time) : weight ξ ω u v k = 1 := by
  have hv : (27 : R) = 1 := by
    have hz : (13 : R) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero R 13
    calc
      _ = 2 * (13 : R) + 1 := by ring
      _ = 1 := by rw [hz, mul_zero, zero_add]
  have hw' : ω ^ 26 = 1 := by
    rw [show (26 : ℕ) = 13 * 2 from rfl, pow_mul, hw]; ring
  have hω := collapse hw
  have hk : k.val < 26 := k.val_lt
  have he : (26 - k.val) % 2 = k.val % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one k.val with h | h
  · calc
      _ = weight ξ ω u v 0 := by
        rw [weight, weight, ZMod.val_zero, pow_zero, Nat.sub_zero, hw', hω,
          periodic_sign k.val, periodic_sign (26 - k.val), he, h, pow_zero]
      _ = 1 := zero_power hh hx hw' u v
  · calc
      _ = weight ξ ω u v 13 := by
        change _ = amplitude ξ u (ω ^ 13) * amplitude (ξ ^ 2) v (ω ^ 13)
        rw [hw, weight, hω, periodic_sign k.val, periodic_sign (26 - k.val), he, h, pow_one]
      _ = 1 := (half_power hh hx hw u v).trans hv

theorem thirteen_mask [IsDomain R] [CharP R 13] {ξ ω u v : R}
    (hh : ξ + ξ ^ 2 = -1) (hx : ξ ^ 3 = 1) (hw : ω ^ 13 = -1)
    (S : Finset Time) (he : (∑ k ∈ S, weight ξ ω u v k) = 0) : 13 ∣ S.card := by
  apply (CharP.cast_eq_zero_iff R 13 S.card).mp
  simpa only [thirteen_residue hh hx hw, Finset.sum_const, nsmul_eq_mul, mul_one] using he

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
