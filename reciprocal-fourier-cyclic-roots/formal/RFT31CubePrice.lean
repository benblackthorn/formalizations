module

public import RFT31CubeForm

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

/-- Quadratic norm form of the two integer coefficients. -/
abbrev price (a b : ℤ) := a ^ 2 - a*b + b ^ 2

theorem price_nonneg (a b : ℤ) : 0 ≤ price a b := by
  unfold price
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a-b)]

theorem mass_price {u : ℂ} (hu : IsPrimitiveRoot u 3) (a b : ℤ) :
    mass ((a : ℂ) + (b : ℂ)*u) = (price a b : ℂ) := by
  rw [mass, map_add, map_mul, map_intCast, map_intCast, third_star hu, price,
    Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_mul]
  linear_combination ((a : ℂ)*b) * triangle hu + (b : ℂ)^2 * hu.pow_eq_one

theorem mass_color {v : ℂ} (hv : v ^ (3 ^ (s+1)) = 1) : mass v = 1 :=
  CongruenceTorus.torsion_unit
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, pow_pos (by decide : 0 < 3) _, hv⟩)

theorem sector_price {u : ℂ} (hu : IsPrimitiveRoot u 3) (e : Packet s) {c : ℂ}
    (hc : c ∈ classes e) :
    ∃ n : ℤ, 0 ≤ n ∧ mass (sector e c) = (n : ℂ) := by
  obtain ⟨v, hv, a, b, he⟩ := sector_shape hu e hc
  exact ⟨price a b, price_nonneg a b, by rw [he, mass_mul, mass_price hu, mass_color hv, mul_one]⟩

theorem tiny_coord {a b : ℤ} (h : price a b = 1) : -1 ≤ a ∧ a ≤ 1 := by
  unfold price at h
  constructor
  · by_contra hh
    have ht : a ≤ -2 := by omega
    nlinarith [sq_nonneg (a-2*b)]
  · by_contra hh
    have ht : 2 ≤ a := by omega
    nlinarith [sq_nonneg (a-2*b)]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
