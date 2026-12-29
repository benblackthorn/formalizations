module

public import RFT31P30Triples
public import RFT31FaceSix
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

open RFT31.OriginalSix.Pilot (dBlock eBlock qBlock fBlock)

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P31

open P30

/-- At a primitive sixth root z, the third root and its inverse are
z-1 and -z. These four sums keep even and odd slots separate. -/
noncomputable abbrev evenLow (z x : ℂ) := z*D x + (1-z)*Dm x - Qm x
/-- Odd part of the low amplitude of family 31. -/
noncomputable abbrev oddLow (z x : ℂ) := -z*D x + Dm x + (z-1)*Qm x
/-- Even part of the high amplitude of family 31. -/
noncomputable abbrev evenHigh (z x : ℂ) := 1 + (z-1)*Q x
/-- Odd part of the high amplitude of family 31. -/
noncomputable abbrev oddHigh (z x : ℂ) := 1 - z*Q x

variable {z x : ℂ}

theorem opposite (hz : IsPrimitiveRoot z 6) : z⁻¹ = 1-z := by
  apply mul_left_cancel₀ (hz.ne_zero (by decide))
  rw [mul_inv_cancel₀ (hz.ne_zero (by decide))]
  calc
    _ = z - z^2 := by rw [Displayed.square hz]; ring
    _ = _ := by ring

private theorem jet (hx : x^13 = 1) :
    D x + Q x - 2*Dm x + Q x*Dm x - 2*D x*Q x + Q x^2 = 0 := by
  calc
    _ = (x^13-1)*(-x-x^2+x^3+x^4+x^5) := by
      unfold D Q Dm dBlock qBlock eBlock
      ring
    _ = 0 := by rw [hx, sub_self, zero_mul]

/-- This is the vanishing determinant, not the whole mixed coefficient:
the latter also carries w − w⁻¹. The third-root multiplier is z−1. -/
theorem cross (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    oddHigh z x * evenLow z⁻¹ x⁻¹ = evenHigh z x * oddLow z⁻¹ x⁻¹ := by
  obtain ⟨p,q,_,s⟩ := mirror hx
  apply sub_eq_zero.mp
  calc
    _ = (z-1)*(D x + Q x - 2*Dm x + Q x*Dm x - 2*D x*Q x + Q x^2) +
        (z^2-z+1)*Q x*(Q x-D x) := by
      unfold oddHigh evenLow evenHigh oddLow
      rw [p,q,s, opposite hz]
      ring
    _ = 0 := by rw [jet hx, Displayed.square hz]; ring

private theorem gap (hx : x^13 = 1) :
    3*Q x*Qm x - (2-Q x)*(2-Qm x) = 2 * total x := by
  have pair : Q x*Qm x = 3 + D x + Dm x := by
    apply sub_eq_zero.mp
    calc
      _ = (x^13-1)*(3+x+x^3+x^4) := by
        unfold Q Qm D Dm qBlock fBlock dBlock eBlock
        ring
      _ = 0 := by rw [hx, sub_self, zero_mul]
  calc
    _ = 2*(Q x*Qm x) - 4 + 2*(Q x+Qm x) := by ring
    _ = _ := by rw [pair]; unfold total; ring

private theorem constants (hz : IsPrimitiveRoot z 6) :
    (2-z)*(2-z⁻¹) = 3 ∧ (2*z-1)*(2*z⁻¹-1) = 3 := by
  rw [opposite hz]
  constructor
  · calc
      _ = 3 - (z^2-z+1) := by ring
      _ = 3 := by rw [Displayed.square hz]; ring
  · calc
      _ = 3 - 4*(z^2-z+1) := by ring
      _ = 3 := by rw [Displayed.square hz]; ring

theorem plus (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    (evenLow z x + oddLow z x)*(evenLow z⁻¹ x⁻¹ + oddLow z⁻¹ x⁻¹) +
    (evenHigh z x + oddHigh z x)*(evenHigh z⁻¹ x⁻¹ + oddHigh z⁻¹ x⁻¹) =
      27 - 2 * total x := by
  obtain ⟨p,q,r,s⟩ := mirror hx
  calc
    _ = ((2-z)*(2-z⁻¹))*((Qm x-Dm x)*(Q x-D x)) + (2-Q x)*(2-Qm x) := by
      unfold evenLow oddLow evenHigh oddHigh
      rw [p,q,r,s]
      ring
    _ = 3*(Q x*Qm x + (Qm x-Dm x)*(Q x-D x)) -
        (3*Q x*Qm x - (2-Q x)*(2-Qm x)) := by rw [(constants hz).1]; ring
    _ = _ := by rw [norm_minus hx, gap hx]; ring

theorem minus (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) :
    (evenLow z x - oddLow z x)*(evenLow z⁻¹ x⁻¹ - oddLow z⁻¹ x⁻¹) +
    (evenHigh z x - oddHigh z x)*(evenHigh z⁻¹ x⁻¹ - oddHigh z⁻¹ x⁻¹) = 27 := by
  obtain ⟨p,q,r,s⟩ := mirror hx
  calc
    _ = (z*z⁻¹)*((2*D x-Dm x-Qm x)*(2*Dm x-D x-Q x)) +
        ((2*z-1)*(2*z⁻¹-1))*(Q x*Qm x) := by
      unfold evenLow oddLow evenHigh oddHigh
      rw [p,q,r,s]
      ring
    _ = ((2-Q x)*(2-Qm x) + (2*D x-Dm x-Qm x)*(2*Dm x-D x-Q x)) +
        (3*Q x*Qm x - (2-Q x)*(2-Qm x)) := by
      rw [mul_inv_cancel₀ (hz.ne_zero (by decide)), (constants hz).2]
      ring
    _ = _ := by rw [norm_plus hx, gap hx]; ring

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P31
