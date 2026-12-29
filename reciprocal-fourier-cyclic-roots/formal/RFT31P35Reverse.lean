module

public import RFT31FurtherDigits
public import RFT31FurtherInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P35

open NinthRoster Displayed

/-- Reflection of the actual time slots within input 5. -/
@[expose] def turn : Equiv.Perm Time where
  toFun i := 19 - i
  invFun i := 19 - i
  left_inv i := sub_sub_cancel 19 i
  right_inv i := sub_sub_cancel 19 i

/-- A and B have opposite heights. Only the nonstatic slots carry
the extra half-turn. These are digit tests, not lag evaluations. -/
theorem labelled (i : Time) :
    ((turn i).val + i.val = 19 ∨ (turn i).val + i.val = 45) ∧
    (X 5).height true (turn i) = -(X 5).height false i ∧
    ((X 5).height false i = 0 ∧
      ((X 5).color false i + (X 5).color true (turn i) = 0 ∨
       (X 5).color false i + (X 5).color true (turn i) = 6) ∨
     (X 5).height false i = -1 ∧
      ((X 5).color false i + (X 5).color true (turn i) = 3 ∨
       (X 5).color false i + (X 5).color true (turn i) = 9)) := by
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 26).toEquiv.surjective i
  fin_cases j <;> decide

/-- z is the sixth root, w the common frequency, t the rotated parameter. -/
@[expose] noncomputable def word (b : Bool) (z w t : ℂ) : ℂ :=
  ∑ i : Time, w^i.val * (z ^ (X 5).color b i * t ^ (X 5).height b i)

variable {z w t : ℂ}

theorem forward (hz : z ≠ 0) (w : ℂ) (a : Fin 6) (b : Bool) :
    (∑ i : Time, w^i.val * z ^ sampleDigit (X 5) a b i) =
      word b z w (z^a.val) := by
  unfold word
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [sampleDigit, zpow_add₀ hz, zpow_mul, zpow_natCast, zpow_natCast]

theorem reciprocal (hz : z ≠ 0) (w : ℂ) (a : Fin 6) (b : Bool) :
    (∑ i : Time, (w^i.val * z ^ sampleDigit (X 5) a b i)⁻¹) =
      word b z⁻¹ w⁻¹ (z^a.val)⁻¹ := by
  rw [← inv_pow, ← forward (inv_ne_zero hz)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_inv_rev, inv_pow, inv_zpow, mul_comm]

theorem reflected_inverse (ht : t ≠ 0) : (-(t⁻¹))⁻¹ = -t := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero ht))
  rw [mul_inv_cancel₀ (neg_ne_zero.mpr (inv_ne_zero ht)), neg_mul_neg, inv_mul_cancel₀ ht]

private theorem coordinate (hz : IsPrimitiveRoot z 6) (ht : t ≠ 0) (p r : ℕ) (d : ℤ)
    (h : d = 0 ∧ (p+r = 0 ∨ p+r = 6) ∨ d = -1 ∧ (p+r = 3 ∨ p+r = 9)) :
    z^r * t^(-d) = (z⁻¹)^p * (-(t⁻¹))^d := by
  have hn : z^p ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  apply mul_left_cancel₀ hn
  rw [inv_pow, ← mul_assoc, ← mul_assoc, ← pow_add, mul_inv_cancel₀ hn, one_mul]
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have he : z^(p+r) = 1 := by
      rcases h with a | b
      · rw [a, pow_zero]
      · rw [b, hz.pow_eq_one]
    rw [he, one_mul, neg_zero, zpow_zero, zpow_zero]
  · have ho : z^(p+r) = -1 := by
      rcases h with a | b
      · rw [a, Displayed.cube hz]
      · rw [b, show z^9 = z^3 * z^6 from pow_add z 3 6,
          hz.pow_eq_one, mul_one, Displayed.cube hz]
    rw [ho, neg_neg, zpow_one, zpow_neg_one, reflected_inverse ht, neg_one_mul]

private theorem character (hw : w^26 = 1) (i : Time) :
    w ^ (turn i).val = w^19 * (w⁻¹)^i.val := by
  have hn : w ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 26 ≠ 0)] at hw
    exact zero_ne_one hw
  apply mul_right_cancel₀ (pow_ne_zero i.val hn)
  rw [← pow_add, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero i.val hn), mul_one]
  rcases (labelled i).1 with h | h
  · rw [h]
  · rw [h, show w^45 = w^19 * w^26 from pow_add w 19 26, hw, mul_one]

/-- Reindex inside B; k itself is unchanged. In particular the multiplier
is w¹⁹, not w⁶. The rotated parameter is inverted and negated. -/
theorem reflected (hz : IsPrimitiveRoot z 6) (hw : w^26 = 1) (ht : t ≠ 0) :
    word true z w t = w^19 * word false z⁻¹ w⁻¹ (-(t⁻¹)) := by
  let f (i : Time) := w^i.val * (z ^ (X 5).color true i * t ^ (X 5).height true i)
  calc
    _ = ∑ i : Time, f (turn i) := (Equiv.sum_comp turn f).symm
    _ = _ := by
      rw [word, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      obtain ⟨_,hd,h⟩ := labelled i
      dsimp only [f]
      rw [character hw i, hd, coordinate hz ht _ _ _ h, mul_assoc]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P35
