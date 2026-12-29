module

public import RFT31A31Conductor

import RFT31LiteralTap

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Parameters p=q⁵ and w=ωᵏ. Relative to A31 the four trace positions
D,E,Q,F become Q,F,E,D. The odd factor w is NOT squared. -/
@[expose] def low32 (p w : ℂ) : ℂ :=
  (-p^8 + w*p^8) * qBlock (w^2) +
    (-p^4 + w) * fBlock (w^2) + (-1 + w*p^4) * dBlock (w^2)

/-- High part of the family 32 amplitude. -/
@[expose] def high32 (p w : ℂ) : ℂ :=
  (1+w) + (p^4 + w*p^8) * eBlock (w^2)

open RFT31.OriginalSix.LiteralTap renaming tap → tap32

private theorem raw32 (q z w : ℂ) :
    wave p32A q z w = (1+w)+(q^8+w*q^4)*eBlock (w^2) +
      z⁻¹ * ((q^3+w*q^9) * qBlock (w^2) +
             (q^7+w*q^5) * fBlock (w^2) +
             (q^11+w*q) * dBlock (w^2)) := by
  unfold wave
  simp only [Label, Fin.sum_univ_succ, Fin.sum_univ_zero]
  let t := tap32 q z w
  change
    t 0 0 0 + (t 1 0 0 + (t 2 11 (-1) + (
    t 3 1 (-1) + (t 4 3 (-1) + (t 5 9 (-1) + (
    t 6 11 (-1) + (t 7 1 (-1) + (t 8 8 0 + (
    t 9 4 0 + (t 10 3 (-1) + (t 11 9 (-1) + (
    t 12 3 (-1) + (t 13 9 (-1) + (t 14 7 (-1) + (
    t 15 5 (-1) + (t 16 7 (-1) + (t 17 5 (-1) + (
    t 18 11 (-1) + (t 19 1 (-1) + (t 20 8 0 + (
    t 21 4 0 + (t 22 7 (-1) + (t 23 5 (-1) + (
    t 24 8 0 + (t 25 4 0 + (0)))))))))))))))))))))))))) = _
  simp only [t, tap32, dBlock, qBlock, eBlock, fBlock, zpow_zero, zpow_neg_one]
  ring

theorem row_wave32 {q : ℂ} (hq : q^12 = 1) (h6 : q^6 = -1) (z w : ℂ) :
    wave p32A q z w = high32 (q^5) w + (q^5/z) * low32 (q^5) w := by
  have short (i : ℕ) : (q^5)^i = q^((5*i)%12) := by
    rw [← pow_mul]
    symm
    calc
      _ = q^((5*i)%12) * (q^12)^((5*i)/12) := by simp only [hq, one_pow, mul_one]
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have p4 : (q^5)^4 = q^8 := short 4
  have p8 : (q^5)^8 = q^4 := short 8
  have e9 : q^3 = -q^9 := by linear_combination q^3*h6
  have e7 : q^7 = -q := by linear_combination q*h6
  have e11 : q^11 = -q^5 := by linear_combination q^5*h6
  have e13 : q^5*q^8 = q := by linear_combination q*hq
  rw [raw32, low32, high32, p4, p8, e9, e7, e11, div_eq_mul_inv]
  linear_combination z⁻¹*(fBlock (w^2) - w*dBlock (w^2))*e13

end RFT31.OriginalSix.Pilot
