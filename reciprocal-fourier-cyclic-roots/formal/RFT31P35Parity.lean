module

public import RFT31P35Rows
public import RFT31P31Four
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

open RFT31.OriginalSix.Pilot (dBlock eBlock qBlock fBlock)

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P35

open P30 P31

variable {z x : ℂ}

/-- At w=x, A uses the plus combinations at the reciprocal argument. -/
theorem positive (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    lowerRow z x = evenLow z x⁻¹ + oddLow z x⁻¹ ∧
    staticRow z x = evenHigh z x⁻¹ + oddHigh z x⁻¹ := by
  obtain ⟨p,q,r,s⟩ := mirror hx
  unfold lowerRow staticRow evenLow oddLow evenHigh oddHigh
  rw [p,q,r,s,hx, show z^5 = z^3*z^2 from pow_add z 3 2,
    show z^4 = z^3*z from pow_succ z 3, Displayed.cube hz, Displayed.square hz]
  unfold D Dm Q Qm dBlock eBlock qBlock fBlock
  constructor <;> ring

/-- Corrected odd sign: 7 and 11 are odd, 8 is even. The coefficient
is u²−u with u=z². No norm has been taken here. -/
theorem odd_high (z : ℂ) (hx : x^13 = 1) :
    staticRow z (-x) = (z^4-z^2) * Qm x := by
  unfold staticRow Qm fBlock
  rw [show (-x)^13 = -(x^13) by ring, hx]
  ring

theorem negative (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    lowerRow z (-x) = -(evenLow z x⁻¹ - oddLow z x⁻¹) ∧
    staticRow z (-x) = -(evenHigh z x⁻¹ - oddHigh z x⁻¹) := by
  obtain ⟨p,q,r,s⟩ := mirror hx
  rw [odd_high z hx]
  unfold lowerRow evenLow oddLow evenHigh oddHigh
  rw [p,q,r,s, show (-x)^13 = -(x^13) by ring, hx,
    show z^5 = z^3*z^2 from pow_add z 3 2, show z^4 = z^3*z from pow_succ z 3,
    Displayed.cube hz, Displayed.square hz]
  unfold D Dm Q Qm dBlock eBlock qBlock fBlock
  constructor <;> ring

theorem even_norm (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    lowerRow z x * lowerRow z⁻¹ x⁻¹ + staticRow z x * staticRow z⁻¹ x⁻¹ =
      27 - 2 * total x := by
  have hi : (x⁻¹)^13 = 1 := by rw [inv_pow, hx, inv_one]
  obtain ⟨a,b⟩ := positive hz hx
  obtain ⟨c,d⟩ := positive hz.inv hi
  rw [a,b,c,d, P31.plus hz hi]
  obtain ⟨p,q,r,s⟩ := mirror hx
  unfold total
  rw [p,q,r,s]
  ring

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
  have hj : (x⁻¹)^13 = 1 := by rw [inv_pow, hx, inv_one]
  obtain ⟨a,b⟩ := negative hz hx
  obtain ⟨c,d⟩ := negative hz.inv hj
  rw [hi,a,b,c,d]
  simp only [neg_mul_neg]
  exact P31.minus hz hj

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P35
