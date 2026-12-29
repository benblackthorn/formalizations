module

public import Cyc22CenteredDisplacement

/-! The cubic, fourth-order and complementary coefficient equations force both normalized fibres. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

/-- Third and fourth orders, a nonzero minority label normalized up to sign,
and coefficients 6, 5, 4 and 3 of the product of the six-root and five-root polynomials. -/
structure Higher (j : Jet) : Prop where
  third : 3 * j.v = j.J
  fourth : 10 * j.E ^ 2 + 3 * j.w = 2 * j.E ^ 2
  unit : 1 + j.E = j.J ∨ 1 + j.E = -j.J
  coeff6 : j.D - j.A + 2 * j.u * j.v = 0
  coeff5 : j.B + j.u * (j.u ^ 2 - j.w) - j.v ^ 2 - j.w * j.u = 0
  coeff4 : j.u * j.D - j.v * (j.u ^ 2 - j.w) + j.w * j.v + j.A * j.u = 0
  coeff3 : -j.v * (j.D + j.A) + j.w * (j.u ^ 2 - j.w) - j.u * j.B = 0

theorem high_rows {j : Jet} (h : Higher j) : j.v = 4 * j.J ∧ j.w = j.E ^ 2 := by
  constructor
  · apply mul_left_cancel₀ (show (3 : F) ≠ 0 by decide)
    rw [h.third, ← mul_assoc, show (3 : F) * 4 = 1 by decide, one_mul]
  · apply mul_left_cancel₀ (show (3 : F) ≠ 0 by decide)
    have e : 3 * j.w = (2 - 10) * j.E ^ 2 := by linear_combination h.fourth
    rw [e, show (2 : F) - 10 = 3 by decide]

private theorem complement {j : Jet} (l : Lower j) (h : Higher j) :
    j.B = 4 * j.E ^ 3 + 16 * j.J ^ 2 ∧ j.D + j.A = -4 * j.E * j.J := by
  obtain ⟨hv, hw⟩ := high_rows h
  have e := h.coeff5
  have f := h.coeff4
  rw [row_second l, hv, hw] at e f
  constructor
  · linear_combination e
  · apply mul_left_cancel₀ (mul_ne_zero (show (-2 : F) ≠ 0 by decide) l.active)
    linear_combination f

theorem zero_cubic {j : Jet} (l : Lower j) (h : Higher j) : j.J = 0 := by
  obtain ⟨hv, hw⟩ := high_rows h
  obtain ⟨hb, ha⟩ := complement l h
  have e := h.coeff3
  rw [row_second l, hv, hw, hb, ha] at e
  have f : 11 * j.E ^ 4 + 48 * j.E * j.J ^ 2 = 0 := by linear_combination e
  rw [show (11 : F) = 0 by decide, zero_mul, zero_add] at f
  have hn := mul_ne_zero (show (48 : F) ≠ 0 by decide) l.active
  have hz := (mul_eq_zero.mp f).resolve_left hn
  rw [pow_two] at hz
  exact (mul_eq_zero.mp hz).elim id id

/-- Specified normalized tuple of centred polynomial coefficients. -/
@[expose] def normal : Jet := ⟨0, 0, 0, -3, -1, 0, 2, 0, 1, 0, -4, 0⟩

theorem forced {j : Jet} (l : Lower j) (h : Higher j) : j = normal := by
  obtain ⟨ht, hr, hd, hc⟩ := column_values l
  obtain ⟨hv, hw⟩ := high_rows h
  obtain ⟨hb, ha⟩ := complement l h
  have hu := row_second l
  have hz := zero_cubic l h
  have he : j.E = -1 := by
    have eq := h.unit
    rw [hz, neg_zero, or_self] at eq
    linear_combination eq
  have hdif := h.coeff6
  rw [hz, mul_zero] at hv
  rw [hv, mul_zero, add_zero] at hdif
  rw [hz, mul_zero] at ha
  have hA : j.A = 0 := by
    apply mul_left_cancel₀ (show (2 : F) ≠ 0 by decide)
    linear_combination ha - hdif
  rw [hA, add_zero] at ha
  calc
    j = ⟨j.t, j.r, j.d, j.c, j.E, j.J, j.u, j.v, j.w, j.A, j.B, j.D⟩ := rfl
    _ = normal := by
      rw [ht, hr, hd, hc, hu, hv, hw, hA, hb, ha, he, hz]; rfl

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
