module

public import RFT31P30Forms
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30

/-- A reciprocal product on the same frequency. Neither inversion is a
conjugation assumption on the free nonzero parameter t. -/
private theorem cancel_pair (u v a b A B t : ℂ) (hu : u * v = 1) (ht : t ≠ 0) :
    u * (a + t * b) * (v * (A + t⁻¹ * B)) + (A - t⁻¹ * B) * (a - t * b) =
      2 * (a * A + b * B) := by
  calc
    _ = (u*v) * ((a + t*b) * (A + t⁻¹*B)) + (A - t⁻¹*B) * (a - t*b) := by ring
    _ = 2 * (a*A + (t*t⁻¹)*(b*B)) := by rw [hu]; ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul]

variable {z x t : ℂ}

private theorem away (hx : x^13 = 1) : x ≠ 0 := by
  intro h
  rw [h, zero_pow (by decide : 13 ≠ 0)] at hx
  exact zero_ne_one hx

private theorem balances (hz : IsPrimitiveRoot z 6) : z^2 * z^4 = 1 := by
  rw [← pow_add]
  exact hz.pow_eq_one

theorem even_product (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) (ht : t ≠ 0) :
    bank false z x t * bank false z⁻¹ x⁻¹ t⁻¹ +
    bank true z x t * bank true z⁻¹ x⁻¹ t⁻¹ = 54 - 4 * total x := by
  obtain ⟨a,b⟩ := positive hz hx t
  obtain ⟨c,d⟩ := positive hz.inv (x := x⁻¹) (by rw [inv_pow, hx, inv_one]) t⁻¹
  obtain ⟨p,q,r,s⟩ := mirror hx
  simp only [p,q,r,s, complement_pow hz.pow_eq_one 2 4 rfl,
    complement_pow hz.pow_eq_one 4 2 rfl, inv_inv] at c d
  have hu : x^3 * (x⁻¹)^3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ (away hx), one_pow]
  rw [a,b,c,d, cancel_pair _ _ _ _ _ _ _ hu ht]
  calc
    _ = 2 * ((2-Q x)*(2-Qm x) + (z^2*z^4) *
        ((2*D x - Dm x - Qm x)*(2*Dm x - D x - Q x))) := by ring
    _ = _ := by rw [balances hz, one_mul, norm_plus hx]; ring

private theorem odd_constants (hz : IsPrimitiveRoot z 6) :
    (z^2-z^4)*(z^4-z^2) = 3 ∧ (1-z^4)*(1-z^2) = 3 := by
  constructor
  · rw [fourth hz, Displayed.square hz]
    calc
      _ = 3 - 4 * (z^2-z+1) := by ring
      _ = 3 := by rw [Displayed.square hz]; ring
  · calc
      _ = 1 - (z^2+z^4) + z^2*z^4 := by ring
      _ = 3 := by rw [balances hz, fourth hz, Displayed.square hz]; ring

theorem odd_product (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) (ht : t ≠ 0) :
    bank false z (-x) t * bank false z⁻¹ (-x)⁻¹ t⁻¹ +
    bank true z (-x) t * bank true z⁻¹ (-x)⁻¹ t⁻¹ = 54 := by
  obtain ⟨a,b⟩ := negative hz hx t
  obtain ⟨c,d⟩ := negative hz.inv (x := x⁻¹) (by rw [inv_pow, hx, inv_one]) t⁻¹
  obtain ⟨p,q,r,s⟩ := mirror hx
  simp only [p,q,r,s, complement_pow hz.pow_eq_one 2 4 rfl,
    complement_pow hz.pow_eq_one 4 2 rfl, inv_inv] at c d
  have hi : (-x)⁻¹ = -(x⁻¹) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (away hx))
    rw [mul_inv_cancel₀ (neg_ne_zero.mpr (away hx)), neg_mul_neg, mul_inv_cancel₀ (away hx)]
  have hu : (-x)^3 * (-(x⁻¹))^3 = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_inv_cancel₀ (away hx), one_pow]
  rw [hi,a,b,c,d, neg_mul_neg, cancel_pair _ _ _ _ _ _ _ hu ht]
  obtain ⟨hv,hf⟩ := odd_constants hz
  calc
    _ = 2 * (((z^2-z^4)*(z^4-z^2))*(Q x*Qm x) +
        ((1-z^4)*(1-z^2))*((Qm x-Dm x)*(Q x-D x))) := by ring
    _ = 2 * (3 * (Q x*Qm x + (Qm x-Dm x)*(Q x-D x))) := by rw [hv,hf]; ring
    _ = 54 := by rw [norm_minus hx]; norm_num

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30
