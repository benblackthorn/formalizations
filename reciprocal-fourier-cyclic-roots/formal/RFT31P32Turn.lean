module

public import RFT31P31Rows
import Mathlib.Algebra.GroupWithZero.Basic

public section

open RFT31.OriginalSix.Pilot (dBlock eBlock qBlock fBlock)

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P32

open P30 P31

/-- Only the triple arguments are doubled. The physical character stays w. -/
theorem twice {x : ℂ} (hx : x^13 = 1) :
    D (x^2) = Q x ∧ Dm (x^2) = Qm x ∧ Q (x^2) = Dm x ∧ Qm (x^2) = D x := by
  refine ⟨?_,?_,?_,?_⟩
  · apply sub_eq_zero.mp
    calc
      _ = (x^13-1)*x^5 := by unfold D Q dBlock qBlock; ring
      _ = 0 := by rw [hx, sub_self, zero_mul]
  · apply sub_eq_zero.mp
    calc
      _ = (x^13-1)*(x^7+x^11) := by unfold Dm Qm eBlock fBlock; ring
      _ = 0 := by rw [hx, sub_self, zero_mul]
  · unfold Q Dm qBlock eBlock
    ring
  · apply sub_eq_zero.mp
    calc
      _ = (x^13-1)*(x+x^3+x^9) := by unfold Qm D fBlock dBlock; ring
      _ = 0 := by rw [hx, sub_self, zero_mul]

theorem same_total {x : ℂ} (hx : x^13 = 1) : total (x^2) = total x := by
  obtain ⟨a,b,c,d⟩ := twice hx
  unfold total
  rw [a,b,c,d]
  ring

theorem invert_minus {t : ℂ} (ht : t ≠ 0) : (-t)⁻¹ = -(t⁻¹) := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr ht)
  rw [mul_inv_cancel₀ (neg_ne_zero.mpr ht), neg_mul_neg, mul_inv_cancel₀ ht]

theorem rotate {w : ℂ} (hw : w ≠ 0) (z y r : ℂ) :
    w * (r * low z y w⁻¹ + high z y w⁻¹) =
      r * (oddLow z y + w*evenLow z y) + (oddHigh z y + w*evenHigh z y) := by
  calc
    _ = r * ((w*w⁻¹)*oddLow z y + w*evenLow z y) +
      ((w*w⁻¹)*oddHigh z y + w*evenHigh z y) := by unfold low high; ring
    _ = _ := by rw [mul_inv_cancel₀ hw]; ring

theorem return_B {w : ℂ} (hw : w ≠ 0) (z y t m : ℂ) :
    w * (m * (high z y w⁻¹ - (-t) * low z y w⁻¹)) =
      m * (t * (oddLow z y + w*evenLow z y) + (oddHigh z y + w*evenHigh z y)) := by
  calc
    _ = m * (w * (t * low z y w⁻¹ + high z y w⁻¹)) := by ring
    _ = _ := by rw [rotate hw]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P32
