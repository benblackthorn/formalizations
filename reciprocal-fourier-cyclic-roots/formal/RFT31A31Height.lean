module

public import RFT31A31Wave
public import Mathlib.Algebra.BigOperators.Fin

import RFT31LiteralTap

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Block of powers at exponents one, three and nine. -/
@[expose] def dBlock (x : ℂ) : ℂ := x + x^3 + x^9
/-- Block of powers at exponents two, five and six. -/
@[expose] def qBlock (x : ℂ) : ℂ := x^2 + x^5 + x^6
/-- Block of powers at exponents four, ten and twelve. -/
@[expose] def eBlock (x : ℂ) : ℂ := x^4 + x^10 + x^12
/-- Block of powers at exponents seven, eight and eleven. -/
@[expose] def fBlock (x : ℂ) : ℂ := x^7 + x^8 + x^11

/-- Lower height -1. The coefficients are in the order (even,odd)
at each of D,E,F. Here u=q⁴, so q⁸=u². -/
@[expose] def low (q w : ℂ) : ℂ :=
  (-q^8 + w*q^8) * dBlock (w^2) +
    (-q^4 + w) * eBlock (w^2) + (-1 + w*q^4) * fBlock (w^2)

/-- Higher height zero. -/
@[expose] def high (q w : ℂ) : ℂ :=
  (1+w) + (q^4 + w*q^8) * qBlock (w^2)

open RFT31.OriginalSix.LiteralTap renaming tap → rawAt

private theorem raw_wave (q z w : ℂ) :
    wave p31A q z w = high q w +
      z⁻¹ * ((q^3+w*q^9) * dBlock (w^2) +
             (q^11+w*q) * eBlock (w^2) +
             (q^7+w*q^5) * fBlock (w^2)) := by
  unfold wave
  simp only [Label, Fin.sum_univ_succ, Fin.sum_univ_zero]
  let p := rawAt q z w
  change
    p 0 0 0 + (p 1 0 0 + (p 2 3 (-1) + (
    p 3 9 (-1) + (p 4 4 0 + (p 5 8 0 + (
    p 6 3 (-1) + (p 7 9 (-1) + (p 8 11 (-1) + (
    p 9 1 (-1) + (p 10 4 0 + (p 11 8 0 + (
    p 12 4 0 + (p 13 8 0 + (p 14 7 (-1) + (
    p 15 5 (-1) + (p 16 7 (-1) + (p 17 5 (-1) + (
    p 18 3 (-1) + (p 19 9 (-1) + (p 20 11 (-1) + (
    p 21 1 (-1) + (p 22 7 (-1) + (p 23 5 (-1) + (
    p 24 11 (-1) + (p 25 1 (-1) + (0)))))))))))))))))))))))))) = _
  simp only [p, rawAt, high, dBlock, qBlock, eBlock, fBlock,
    zpow_zero, zpow_neg_one]
  ring

theorem row_wave {q : ℂ} (h6 : q^6 = -1) (z w : ℂ) :
    wave p31A q z w = high q w + (q/z) * low q w := by
  have a : q^3 = -(q*q^8) := by
    linear_combination (q^3) * h6
  have b : q^11 = -(q*q^4) := by
    linear_combination (q^5) * h6
  have c : q^7 = -q := by
    linear_combination q * h6
  rw [raw_wave, a, b, c, low, div_eq_mul_inv]
  ring

end RFT31.OriginalSix.Pilot
