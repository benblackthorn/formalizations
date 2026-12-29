module

public import RFT31MotionStatement
import RFT31IncidenceOrder
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

theorem turnNonzero (p : Turn) : p.a ≠ 0 := by
  intro h
  have ht := p.twelfth
  simp [h] at ht

theorem turnInjective (p : Turn) : Function.Injective (turn p) := by
  intro x y h
  unfold turn at h
  have he := mul_left_cancel₀ (turnNonzero p) h
  cases hr : p.reflect <;> simpa [hr] using he

theorem turnNorm (p : Turn) {t : ℂ} (ht : ‖t‖ = 1) : ‖turn p t‖ = 1 := by
  rw [turn, norm_mul, Complex.norm_eq_one_of_pow_eq_one p.twelfth (by decide), one_mul]
  cases hr : p.reflect <;> simp [ht]

theorem turnTorsion (p : Turn) {t : ℂ} (ht : IsOfFinOrder t) :
    IsOfFinOrder (turn p t) := by
  have ha : IsOfFinOrder p.a := isOfFinOrder_iff_pow_eq_one.mpr ⟨12,by decide,p.twelfth⟩
  unfold turn
  apply ha.mul
  split
  · rw [← one_div]
    exact CongruenceTorus.Indexed.quotient_order IsOfFinOrder.one ht
  · exact ht

theorem turnTwelfth (p : Turn) (t : ℂ) : turn p t ^ 12 = 1 ↔ t ^ 12 = 1 := by
  rw [turn, mul_pow, p.twelfth, one_mul]
  cases p.reflect <;> simp [inv_pow]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
