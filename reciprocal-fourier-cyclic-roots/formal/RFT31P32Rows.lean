module

public import RFT31P32Turn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Basic

public section

open RFT31.OriginalSix.Pilot (dBlock eBlock qBlock fBlock)

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P32

open P30 P31

variable {z w t : ℂ}

/-- In each f the entries are j, digit at 2j, digit at 2j+1, signed height.
The two low coefficients are the negatives of the interchanged ones. -/
theorem read_A (hz : IsPrimitiveRoot z 6) (hx : (w^2)^13 = 1)
    (hn : w ≠ 0) (ht : t ≠ 0) :
    Adjacent.bank 2 false z w t =
      w * ((-t)⁻¹ * low z ((w^2)^2) w⁻¹ + high z ((w^2)^2) w⁻¹) := by
  let x := w^2
  let f (j p r : ℕ) (d : ℤ) := x^j * (z^p * t^d + w * (z^r * t^d))
  simp only [Adjacent.bank, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change f 0 0 0 0 + f 1 5 0 (-1) + f 2 1 4 (-1) + f 3 5 0 (-1) +
    f 4 4 2 0 + f 5 1 4 (-1) + f 6 1 4 (-1) + f 7 3 2 (-1) +
    f 8 3 2 (-1) + f 9 5 0 (-1) + f 10 4 2 0 + f 11 3 2 (-1) +
    f 12 4 2 0 = w * ((-t)⁻¹ * low z (x^2) w⁻¹ + high z (x^2) w⁻¹)
  rw [rotate hn, invert_minus ht]
  simp only [f, zpow_neg_one, zpow_zero]
  obtain ⟨a,b,c,d⟩ := twice (x := x) hx
  unfold evenLow oddLow evenHigh oddHigh
  rw [a,b,c,d]
  unfold D Dm Q Qm dBlock eBlock qBlock fBlock
  rw [show z^5 = z^3*z^2 from pow_add z 3 2, show z^4 = z^3*z from pow_succ z 3,
    Displayed.cube hz, Displayed.square hz]
  ring

/-- The B anchor is j=8, not j=1. The eight wrapped terms return to
their actual physical pair labels; the multiplier on odd slots is w. -/
theorem read_B (hz : IsPrimitiveRoot z 6) (hx : (w^2)^13 = 1)
    (hn : w ≠ 0) (t : ℂ) :
    Adjacent.bank 2 true z w t =
      w * ((w^2)^8 * (high z⁻¹ ((w^2)^2)⁻¹ w⁻¹ - (-t) * low z⁻¹ ((w^2)^2)⁻¹ w⁻¹)) := by
  let x := w^2
  have hy : (x^2)^13 = 1 := by
    rw [← pow_mul, Nat.mul_comm 2, pow_mul, show x^13 = 1 from hx, one_pow]
  let f (j p r : ℕ) (d : ℤ) := x^j * (z^p * t^d + w * (z^r * t^d))
  simp only [Adjacent.bank, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change f 0 0 1 1 + f 1 0 1 1 + f 2 2 5 1 + f 3 2 5 1 +
    f 4 2 4 0 + f 5 4 3 1 + f 6 2 5 1 + f 7 4 3 1 +
    f 8 0 0 0 + f 9 2 4 0 + f 10 0 1 1 + f 11 2 4 0 +
    f 12 4 3 1 = w * (x^8 * (high z⁻¹ (x^2)⁻¹ w⁻¹ - (-t) * low z⁻¹ (x^2)⁻¹ w⁻¹))
  rw [return_B hn]
  simp only [f, zpow_one, zpow_zero]
  obtain ⟨p,q,r,s⟩ := mirror hy
  obtain ⟨a,b,c,d⟩ := twice (x := x) hx
  apply sub_eq_zero.mp
  calc
    _ = (1-x^13) * (x^4 * ((z-1)-w*z) + (1+x)*(1+w*z)*t +
        (x^5+x^7)*(-z-w)*t + (x^2+x^3+x^6)*(z-1)*(1-w)*t) := by
      unfold evenLow oddLow evenHigh oddHigh
      rw [p,q,r,s, opposite hz, a,b,c,d]
      unfold D Dm Q Qm dBlock eBlock qBlock fBlock
      rw [show z^5 = z^3*z^2 from pow_add z 3 2, show z^4 = z^3*z from pow_succ z 3,
        Displayed.cube hz, Displayed.square hz]
      ring
    _ = 0 := by rw [show x^13 = 1 from hx, sub_self, zero_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P32
