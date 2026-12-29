module

public import RFT31A31Height
public import Mathlib.Basic.Complex.Basic

public section

open RFT31.OriginalSix.Pilot (dBlock eBlock qBlock fBlock)

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30

/-- The two triples of exponents and their negatives modulo thirteen. -/
noncomputable abbrev D := @RFT31.OriginalSix.Pilot.dBlock
/-- Reflected block of powers four, ten and twelve. -/
noncomputable abbrev Dm := @RFT31.OriginalSix.Pilot.eBlock
/-- Power sum at exponents two, five and six for family 30. -/
noncomputable abbrev Q := @RFT31.OriginalSix.Pilot.qBlock
/-- Reflected block of powers seven, eight and eleven. -/
noncomputable abbrev Qm := @RFT31.OriginalSix.Pilot.fBlock
/-- Sum of the constant and all four blocks of powers. -/
noncomputable abbrev total (x : ℂ) := 1 + D x + Dm x + Q x + Qm x

variable {x : ℂ}

theorem complement_pow {n : ℕ} (hx : x ^ n = 1) (a b : ℕ) (hab : a+b = n) :
    (x⁻¹) ^ a = x ^ b := by
  have h : x ^ a * x ^ b = 1 := by rw [← pow_add, hab, hx]
  have hn : x ^ a ≠ 0 := by
    intro z
    rw [z, zero_mul] at h
    exact zero_ne_one h
  rw [inv_pow]
  exact mul_left_cancel₀ hn ((mul_inv_cancel₀ hn).trans h.symm)

private theorem reverse_two (hx : x^13 = 1) :
    D x⁻¹ = Dm x ∧ Q x⁻¹ = Qm x := by
  constructor
  · have firstPower : x⁻¹ = x^12 := by simpa using complement_pow hx 1 12 rfl
    unfold D Dm dBlock eBlock
    rw [complement_pow hx 3 10 rfl, complement_pow hx 9 4 rfl, firstPower]
    ring
  · unfold Q Qm qBlock fBlock
    rw [complement_pow hx 2 11 rfl, complement_pow hx 5 8 rfl, complement_pow hx 6 7 rfl]
    ring

theorem mirror (hx : x^13 = 1) :
    D x⁻¹ = Dm x ∧ Dm x⁻¹ = D x ∧ Q x⁻¹ = Qm x ∧ Qm x⁻¹ = Q x := by
  obtain ⟨a,b⟩ := reverse_two hx
  obtain ⟨c,d⟩ := reverse_two (x := x⁻¹) (by rw [inv_pow, hx, inv_one])
  rw [inv_inv] at c d
  exact ⟨a,c.symm,b,d.symm⟩

theorem geom (hx : x^13 = 1) : total x = if x = 1 then 13 else 0 := by
  by_cases h : x = 1
  · subst x
    norm_num [total, D, Dm, Q, Qm, dBlock, eBlock, qBlock, fBlock]
  rw [ite_eq_right h]
  have p : total x * (x-1) = x^13 - 1 := by
    unfold total D Dm Q Qm dBlock eBlock qBlock fBlock
    ring
  rw [hx, sub_self] at p
  exact (mul_eq_zero.mp p).resolve_right (sub_ne_zero.mpr h)

/-- Exact polynomial remainder, including x=1. -/
theorem norm_plus (hx : x^13 = 1) :
    (2 - Q x) * (2 - Qm x) +
    (2 * D x - Dm x - Qm x) * (2 * Dm x - D x - Q x) = 27 - 2 * total x := by
  apply sub_eq_zero.mp
  calc
    _ = (x^13 - 1) * (21 - 2*x + 2*x^2 + 2*x^4 - 3*x^5 + 3*x^6 -
        3*x^7 + 3*x^8 - 4*x^9 - 2*x^10 - 2*x^11) := by
      unfold total D Dm Q Qm dBlock eBlock qBlock fBlock
      ring
    _ = 0 := by rw [hx, sub_self, zero_mul]

theorem norm_minus (hx : x^13 = 1) :
    Q x * Qm x + (Qm x - Dm x) * (Q x - D x) = 9 := by
  apply sub_eq_zero.mp
  calc
    _ = (x^13 - 1) * (9 - x^5 + x^6 - x^7 + x^8) := by
      unfold D Dm Q Qm dBlock eBlock qBlock fBlock
      ring
    _ = 0 := by rw [hx, sub_self, zero_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30
