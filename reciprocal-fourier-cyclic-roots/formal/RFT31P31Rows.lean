module

public import RFT31AdjacentBanks
public import RFT31P31Four
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Basic

public section

open RFT31.OriginalSix.Pilot (dBlock eBlock qBlock fBlock)

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P31

open P30

/-- Low amplitude assembled from its even and odd parts. -/
noncomputable abbrev low (z x w : ℂ) := evenLow z x + w * oddLow z x
/-- High amplitude assembled from its even and odd parts. -/
noncomputable abbrev high (z x w : ℂ) := evenHigh z x + w * oddHigh z x

variable {z w : ℂ}

private theorem colours (hz : IsPrimitiveRoot z 6) :
    z^4 = -z ∧ z^5 = -(z^2) := by
  constructor
  · rw [show z^4 = z^3*z from pow_succ z 3, Displayed.cube hz, neg_one_mul]
  · rw [show z^5 = z^3*z^2 from pow_add z 3 2, Displayed.cube hz, neg_one_mul]

/-- The thirteen adjacent pairs of the first shore. Each f has the
pair index, even digit, odd digit, then the original signed height. -/
theorem from_A (hz : IsPrimitiveRoot z 6) (w t : ℂ) :
    Adjacent.bank 1 false z w t = t⁻¹ * low z (w^2) w + high z (w^2) w := by
  let x := w^2
  let f (j p r : ℕ) (d : ℤ) := x^j * (z^p * t^d + w * (z^r * t^d))
  simp only [Adjacent.bank, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change f 0 0 0 0 + f 1 1 4 (-1) + f 2 2 4 0 + f 3 1 4 (-1) +
    f 4 5 0 (-1) + f 5 2 4 0 + f 6 2 4 0 + f 7 3 2 (-1) +
    f 8 3 2 (-1) + f 9 1 4 (-1) + f 10 5 0 (-1) + f 11 3 2 (-1) +
    f 12 5 0 (-1) = t⁻¹ * low z x w + high z x w
  simp only [f, zpow_neg_one, zpow_zero]
  unfold low high evenLow oddLow evenHigh oddHigh D Dm Q Qm dBlock eBlock qBlock fBlock
  rw [(colours hz).2, (colours hz).1, Displayed.cube hz, Displayed.square hz]
  ring

/-- B's common factor x = w² retains the original labels. The overrun at pair
index 13 returns to pair 0. The odd multiplier is still w, not w⁻¹. -/
theorem from_B (hz : IsPrimitiveRoot z 6) (hw : w^26 = 1) (t : ℂ) :
    Adjacent.bank 1 true z w t =
      w^2 * (high z⁻¹ (w^2)⁻¹ w - t * low z⁻¹ (w^2)⁻¹ w) := by
  let x := w^2
  have hx : x^13 = 1 := by change (w^2)^13 = 1; rw [← pow_mul]; exact hw
  let f (j p r : ℕ) (d : ℤ) := x^j * (z^p * t^d + w * (z^r * t^d))
  simp only [Adjacent.bank, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change f 0 2 5 1 + f 1 0 0 0 + f 2 4 3 1 + f 3 0 1 1 +
    f 4 4 3 1 + f 5 2 5 1 + f 6 0 1 1 + f 7 0 1 1 +
    f 8 4 2 0 + f 9 4 2 0 + f 10 4 3 1 + f 11 2 5 1 +
    f 12 4 2 0 = x * (high z⁻¹ x⁻¹ w - t * low z⁻¹ x⁻¹ w)
  simp only [f, zpow_one, zpow_zero]
  obtain ⟨p,q,r,s⟩ := mirror hx
  apply sub_eq_zero.mp
  calc
    _ = (1-x^13)*(z-1)*(1-w)*t := by
      unfold low high evenLow oddLow evenHigh oddHigh
      rw [p,q,r,s, opposite hz]
      unfold D Dm Q Qm dBlock eBlock qBlock fBlock
      rw [(colours hz).2, (colours hz).1, Displayed.cube hz, Displayed.square hz]
      ring
    _ = 0 := by rw [hx, sub_self]; ring

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P31
