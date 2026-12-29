module

public import RFT31P30Banks
public import RFT31P30Triples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Basic

public section

open RFT31.OriginalSix.Pilot (dBlock eBlock qBlock fBlock)

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30

/-- Regroup the thirteen physical pairs without specializing any frequency. -/
private theorem from_A (z w t : ℂ) :
    bank false z w t =
      (1 + w^13*z^4)*(1+w+w^2+w^11)*t +
      (z^2 + w^13*z^2)*(w^4+w^6+w^12)*t +
      (z^4 + w^13)*(w^7+w^10)*t +
      (1 + w^13)*w^3 + (z^2 + w^13*z^4)*(w^5+w^9) + (z^4 + w^13*z^2)*w^8 := by
  let f (j p r : ℕ) (d : ℤ) := w^j * (z^p + w^13*z^r) * t^d
  simp only [bank, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change f 0 0 4 1 + f 1 0 4 1 + f 2 0 4 1 + f 3 0 0 0 +
    f 4 2 2 1 + f 5 2 4 0 + f 6 2 2 1 + f 7 4 0 1 +
    f 8 4 2 0 + f 9 2 4 0 + f 10 4 0 1 + f 11 0 4 1 + f 12 2 2 1 = _
  simp only [f, zpow_one, zpow_zero]
  ring

private theorem from_B (z w t : ℂ) :
    bank true z w t =
      (z^5 + w^13*z^3)*(w+w^2+w^3+w^6+w^9)*t⁻¹ +
      (z + w^13*z)*(w^4+w^10+w^12)*t⁻¹ + (z^3 + w^13*z^5)*w^5*t⁻¹ +
      (1 + w^13) + (z^4 + w^13*z^2)*(w^7+w^11) + (z^2 + w^13*z^4)*w^8 := by
  let f (j p r : ℕ) (d : ℤ) := w^j * (z^p + w^13*z^r) * t^d
  simp only [bank, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change f 0 0 0 0 + f 1 5 3 (-1) + f 2 5 3 (-1) + f 3 5 3 (-1) +
    f 4 1 1 (-1) + f 5 3 5 (-1) + f 6 5 3 (-1) + f 7 4 2 0 +
    f 8 2 4 0 + f 9 5 3 (-1) + f 10 1 1 (-1) + f 11 4 2 0 + f 12 1 1 (-1) = _
  simp only [f, zpow_neg_one, zpow_zero]
  ring

variable {z x : ℂ}

theorem fourth (hz : IsPrimitiveRoot z 6) : z^4 = -z := by
  rw [show z^4 = z^3 * z from pow_succ z 3, Displayed.cube hz, neg_one_mul]

private theorem fifth (hz : IsPrimitiveRoot z 6) : z^5 = -(z^2) := by
  rw [show z^5 = z^3 * z^2 from pow_add z 3 2, Displayed.cube hz, neg_one_mul]

/-- Even parity. The w³ factor belongs to A only. -/
theorem positive (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) (t : ℂ) :
    bank false z x t =
      x^3 * ((2-Q x) + t * (z^2 * (2*D x - Dm x - Qm x))) ∧
    bank true z x t =
      (2-Qm x) - t⁻¹ * (z^4 * (2*Dm x - D x - Q x)) := by
  constructor
  · rw [from_A, hx]
    apply sub_eq_zero.mp
    calc
      _ = (x^13-1)*(1+x+x^2)*z^2*t := by
        unfold D Dm Q Qm dBlock eBlock qBlock fBlock
        rw [fourth hz, Displayed.square hz]
        ring
      _ = 0 := by rw [hx, sub_self]; ring
  · rw [from_B, hx]
    unfold D Dm Q Qm dBlock eBlock qBlock fBlock
    rw [fifth hz, fourth hz, Displayed.cube hz, Displayed.square hz]
    ring

/-- Odd parity. The minus on the reflected B pair acts on both coefficients. -/
theorem negative (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) (t : ℂ) :
    bank false z (-x) t =
      (-x)^3 * ((z^2-z^4) * Q x + t * ((1-z^4) * (Qm x - Dm x))) ∧
    bank true z (-x) t =
      -((z^4-z^2) * Qm x - t⁻¹ * ((1-z^2) * (Q x - D x))) := by
  have hm : (-x)^13 = -1 := by
    rw [show (-x)^13 = -(x^13) by ring, hx]
  constructor
  · rw [from_A, hm]
    apply sub_eq_zero.mp
    calc
      _ = (1-x^13)*(1-x+x^2)*(1-z^4)*t := by
        unfold Q Qm Dm qBlock fBlock eBlock
        ring
      _ = 0 := by rw [hx, sub_self]; ring
  · rw [from_B, hm]
    unfold Q Qm D qBlock fBlock dBlock
    rw [fifth hz, fourth hz, Displayed.cube hz]
    ring

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30
