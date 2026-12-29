module

public import RFT31P35Reverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P35

open NinthRoster

/-- At j=7,11 the pair has colours 2,4; at j=8 it has colours 4,2. -/
noncomputable abbrev staticRow (z w : ℂ) :=
  1 + w^13 + (z^2+w^13*z^4)*(w^7+w^11) + (z^4+w^13*z^2)*w^8

/-- Lower row contribution of family 35 grouped by powers thirteen apart. -/
noncomputable abbrev lowerRow (z w : ℂ) :=
  (z^5+w^13)*(w+w^3+w^9) + (z^2+w^13*z^3)*(w^2+w^6) +
    (z^4+w^13*z)*(w^4+w^10+w^12) + (z^3+w^13*z^2)*w^5

/-- Each g uses the original index, colour and height. The two sums
are the two halves of A in order, with no reflection. -/
theorem read_A (z w t : ℂ) :
    word false z w t = staticRow z w + t⁻¹ * lowerRow z w := by
  let f (i : Time) := w^i.val * (z ^ (X 5).color false i * t ^ (X 5).height false i)
  let u (j : Fin (13+13)) := f (ZMod.finEquiv 26 j)
  calc
    _ = ∑ j : Fin (13+13), u j := ((ZMod.finEquiv 26).toEquiv.sum_comp f).symm
    _ = _ := by
      let g (j p : ℕ) (d : ℤ) := w^j * (z^p * t^d)
      rw [Fin.sum_univ_add (a := 13) (b := 13) u]
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
      change (g 0 0 0 + g 1 5 (-1) + g 2 2 (-1) + g 3 5 (-1) + g 4 4 (-1) +
          g 5 3 (-1) + g 6 2 (-1) + g 7 2 0 + g 8 4 0 + g 9 5 (-1) +
          g 10 4 (-1) + g 11 2 0 + g 12 4 (-1)) +
        (g 13 0 0 + g 14 0 (-1) + g 15 3 (-1) + g 16 0 (-1) + g 17 1 (-1) +
          g 18 2 (-1) + g 19 3 (-1) + g 20 4 0 + g 21 2 0 + g 22 0 (-1) +
          g 23 1 (-1) + g 24 4 0 + g 25 1 (-1)) = _
      simp only [g, zpow_neg_one, zpow_zero]
      unfold staticRow lowerRow
      ring

variable {z w t : ℂ}

/-- The lower band of A is the negated nonstatic band of B after reversal. -/
theorem read_B (hz : IsPrimitiveRoot z 6) (hw : w^26 = 1) (ht : t ≠ 0) :
    word true z w t = w^19 * (staticRow z⁻¹ w⁻¹ - t * lowerRow z⁻¹ w⁻¹) := by
  rw [reflected hz hw ht, read_A, reflected_inverse ht, neg_mul, ← sub_eq_add_neg]

theorem pooled (hz : IsPrimitiveRoot z 6) (hw : w^26 = 1) (ht : t ≠ 0) :
    word false z w t * word false z⁻¹ w⁻¹ t⁻¹ +
    word true z w t * word true z⁻¹ w⁻¹ t⁻¹ =
    2 * (lowerRow z w * lowerRow z⁻¹ w⁻¹ + staticRow z w * staticRow z⁻¹ w⁻¹) := by
  have hn : w ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 26 ≠ 0)] at hw
    exact zero_ne_one hw
  have hi : (w⁻¹)^26 = 1 := by rw [inv_pow, hw, inv_one]
  rw [read_A z w t, read_A z⁻¹ w⁻¹ t⁻¹, read_B hz hw ht, read_B hz.inv hi (inv_ne_zero ht)]
  simp only [inv_inv, inv_pow]
  rw [mul_mul_mul_comm (w^19), mul_inv_cancel₀ (pow_ne_zero 19 hn), one_mul]
  calc
    _ = 2 * ((t*t⁻¹)*(lowerRow z w * lowerRow z⁻¹ w⁻¹) +
        staticRow z w * staticRow z⁻¹ w⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P35
