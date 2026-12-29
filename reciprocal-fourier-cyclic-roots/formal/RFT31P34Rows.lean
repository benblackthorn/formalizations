module

public import RFT31AdjacentBanks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P34

/-- The height-zero bank on both shores. The pair at 5,18 has its
colours in the opposite order from 2,15 and 6,19. -/
noncomputable abbrev staticRow (z w : ℂ) :=
  1 + w^13 + (z^2+w^13*z^4)*(w^2+w^6) + (z^4+w^13*z^2)*w^5

/-- The coefficient of t⁻¹ on shore A, before choosing either parity. -/
noncomputable abbrev lowerRow (z w : ℂ) :=
  (z+w^13*z^4)*(w+w^3+w^9) + (1+w^13*z^5)*(w^4+w^10+w^12) +
    (z^3+w^13*z^2)*(w^7+w^11) + (z^2+w^13*z^3)*w^8

/-- Each f gives j and the two actual (colour, height) pairs at 2j,2j+1. -/
theorem read_A (z w t : ℂ) :
    Adjacent.bank 4 false z w t = staticRow z w + t⁻¹ * lowerRow z w := by
  let f (j p : ℕ) (d : ℤ) (r : ℕ) (e : ℤ) :=
    (w^2)^j * (z^p * t^d + w * (z^r * t^e))
  simp only [Adjacent.bank, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change f 0 0 0 1 (-1) + f 1 2 0 1 (-1) + f 2 0 (-1) 4 0 +
    f 3 2 0 3 (-1) + f 4 2 (-1) 1 (-1) + f 5 0 (-1) 3 (-1) +
    f 6 0 (-1) 0 0 + f 7 4 (-1) 4 0 + f 8 4 (-1) 5 (-1) +
    f 9 2 0 4 0 + f 10 2 (-1) 3 (-1) + f 11 4 (-1) 5 (-1) +
    f 12 2 (-1) 5 (-1) = _
  simp only [f, zpow_neg_one, zpow_zero]
  unfold staticRow lowerRow
  ring

/-- Exactly the lower band changes sign: the two heights are not exchanged. -/
theorem read_B {z : ℂ} (hz : IsPrimitiveRoot z 6) (w t : ℂ) :
    Adjacent.bank 4 true z w t = staticRow z w - t⁻¹ * lowerRow z w := by
  let f (j p : ℕ) (d : ℤ) (r : ℕ) (e : ℤ) :=
    (w^2)^j * (z^p * t^d + w * (z^r * t^e))
  simp only [Adjacent.bank, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change f 0 0 0 4 (-1) + f 1 2 0 4 (-1) + f 2 3 (-1) 4 0 +
    f 3 2 0 0 (-1) + f 4 5 (-1) 4 (-1) + f 5 3 (-1) 0 (-1) +
    f 6 3 (-1) 0 0 + f 7 1 (-1) 4 0 + f 8 1 (-1) 2 (-1) +
    f 9 2 0 4 0 + f 10 5 (-1) 0 (-1) + f 11 1 (-1) 2 (-1) +
    f 12 5 (-1) 2 (-1) = _
  simp only [f, zpow_neg_one, zpow_zero]
  unfold staticRow lowerRow
  rw [show z^5 = z^3*z^2 from pow_add z 3 2, show z^4 = z^3*z from pow_succ z 3,
    Displayed.cube hz]
  ring

/-- Both mixed coefficients cancel before specializing the parameter.
The second factor in each product uses inverses of all three arguments. -/
theorem pooled {z t : ℂ} (hz : IsPrimitiveRoot z 6) (w : ℂ) (ht : t ≠ 0) :
    Adjacent.bank 4 false z w t * Adjacent.bank 4 false z⁻¹ w⁻¹ t⁻¹ +
    Adjacent.bank 4 true z w t * Adjacent.bank 4 true z⁻¹ w⁻¹ t⁻¹ =
    2 * (lowerRow z w * lowerRow z⁻¹ w⁻¹ + staticRow z w * staticRow z⁻¹ w⁻¹) := by
  rw [read_A z w t, read_A z⁻¹ w⁻¹ t⁻¹, read_B hz, read_B hz.inv, inv_inv]
  calc
    _ = 2 * ((t*t⁻¹)*(lowerRow z w * lowerRow z⁻¹ w⁻¹) +
        staticRow z w * staticRow z⁻¹ w⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P34
