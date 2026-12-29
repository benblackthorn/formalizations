module

public import RFT31P34Rows
public import RFT31P31Four
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

open RFT31.OriginalSix.Pilot (dBlock eBlock qBlock fBlock)

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P34

open P30 P31

variable {z x : ℂ}

/-- Here x is the physical frequency itself. -/
theorem positive (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    lowerRow z x = evenLow z x + oddLow z x ∧
    staticRow z x = evenHigh z x + oddHigh z x := by
  unfold lowerRow staticRow evenLow oddLow evenHigh oddHigh D Dm Q Qm dBlock eBlock qBlock fBlock
  rw [hx, show z^5 = z^3*z^2 from pow_add z 3 2, show z^4 = z^3*z from pow_succ z 3,
    Displayed.cube hz, Displayed.square hz]
  constructor <;> ring

/-- At w = −x only the lower *combination* gets a leading minus.
The high sum is (z²−z⁴)Q(x), including the odd j=5 pair. -/
theorem negative (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    lowerRow z (-x) = -(evenLow z x - oddLow z x) ∧
    staticRow z (-x) = evenHigh z x - oddHigh z x := by
  have hm : (-x)^13 = -1 := by rw [show (-x)^13 = -(x^13) by ring, hx]
  unfold lowerRow staticRow evenLow oddLow evenHigh oddHigh D Dm Q Qm dBlock eBlock qBlock fBlock
  rw [hm, show z^5 = z^3*z^2 from pow_add z 3 2, show z^4 = z^3*z from pow_succ z 3,
    Displayed.cube hz, Displayed.square hz]
  constructor <;> ring

theorem even_norm (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    lowerRow z x * lowerRow z⁻¹ x⁻¹ + staticRow z x * staticRow z⁻¹ x⁻¹ =
      27 - 2 * total x := by
  obtain ⟨a,b⟩ := positive hz hx
  obtain ⟨c,d⟩ := positive hz.inv (x := x⁻¹) (by rw [inv_pow, hx, inv_one])
  rw [a,b,c,d]
  exact P31.plus hz hx

theorem odd_norm (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    lowerRow z (-x) * lowerRow z⁻¹ (-x)⁻¹ + staticRow z (-x) * staticRow z⁻¹ (-x)⁻¹ =
      27 := by
  have hn : x ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 13 ≠ 0)] at hx
    exact zero_ne_one hx
  have hi : (-x)⁻¹ = -(x⁻¹) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hn)
    rw [mul_inv_cancel₀ (neg_ne_zero.mpr hn), neg_mul_neg, mul_inv_cancel₀ hn]
  obtain ⟨a,b⟩ := negative hz hx
  obtain ⟨c,d⟩ := negative hz.inv (x := x⁻¹) (by rw [inv_pow, hx, inv_one])
  rw [hi,a,b,c,d,neg_mul_neg]
  exact P31.minus hz hx

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P34
