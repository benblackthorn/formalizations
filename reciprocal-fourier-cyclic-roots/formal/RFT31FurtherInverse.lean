module

public import RFT31FurtherReflect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs

open NinthRoster Mod60 Displayed CongruenceTorus

variable {ω ζ : ℂ}

private def shiftBy (j : Time) : Time ≃ Time where
  toFun h := j + h
  invFun i := -j + i
  left_inv h := by simp [← add_assoc]
  right_inv i := by simp [← add_assoc]

private theorem across (ω : ℂ) (k j : Time) :
    character ω k j = character ω j k := by
  simp only [character, ← pow_mul, Nat.mul_comm k.val j.val]

private theorem joined (hω : IsPrimitiveRoot ω 26) (k i j : Time) :
    character ω k (i+j) = character ω k i * character ω k j := by
  have cycle : (ω ^ k.val) ^ 26 = 1 := by
    rw [← pow_mul, Nat.mul_comm k.val, pow_mul, hω.pow_eq_one, one_pow]
  have wrap (n : ℕ) : (ω ^ k.val) ^ (n % 26) = (ω ^ k.val) ^ n := by
    calc
      _ = (ω ^ k.val) ^ (n % 26) * ((ω ^ k.val) ^ 26) ^ (n / 26) := by
        rw [cycle, one_pow, mul_one]
      _ = _ := by rw [← pow_mul (ω ^ k.val) 26, ← pow_add, Nat.mod_add_div]
  simp only [character, ZMod.val_add, wrap, pow_add]

private theorem negative (hω : IsPrimitiveRoot ω 26) (k j : Time) :
    (character ω k j)⁻¹ = character ω k (-j) := by
  have hh : character ω k j * character ω k (-j) = 1 := by
    rw [← joined hω]
    simp [character]
  have hn : character ω k j ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hh
    exact zero_ne_one hh
  exact mul_left_cancel₀ hn ((mul_inv_cancel₀ hn).trans hh.symm)

/-- Orthogonality at the actual labels of ZMod 26, including zero. -/
theorem orthogonal (hω : IsPrimitiveRoot ω 26) (h : Time) :
    (∑ k : Time, character ω k h) = if h = 0 then 26 else 0 := by
  by_cases hz : h = 0
  · subst h
    simp [character, Time, ZMod.card]
  rw [ite_eq_right hz]
  have hn : character ω (1 : Time) h ≠ 1 := by
    change (ω ^ (1 : Time).val) ^ h.val ≠ 1
    rw [ZMod.val_one'' (by decide : 26 ≠ 1), pow_one]
    exact hω.pow_ne_one_of_pos_of_lt (fun he => hz ((ZMod.val_eq_zero h).mp he))
      (ZMod.val_lt h)
  have hs : character ω 1 h * (∑ k : Time, character ω k h) =
      ∑ k : Time, character ω k h := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (shiftBy 1) _ _ ?_
    intro k
    change character ω 1 h * character ω k h = character ω (1+k) h
    rw [across ω 1 h, across ω k h, across ω (1+k) h, joined hω]
  by_contra nz
  exact hn (mul_right_cancel₀ nz (hs.trans (one_mul _).symm))

/-- The inverse uses the negative displacement, not its positive. -/
theorem recover (hω : IsPrimitiveRoot ω 26) (x : Time → ℂ) (h : Time) :
    (∑ k : Time, character ω k (-h) * transform ω x k) = 26 * x h := by
  simp only [transform, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Time, (∑ k : Time, character ω k (-h + j)) * x j := by
      simp only [Finset.sum_mul, joined hω, mul_assoc]
    _ = ∑ j : Time, (if j = h then (26 : ℂ) else 0) * x j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [orthogonal hω, show (-h + j = 0) ↔ j = h by
        rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]]
    _ = _ := by simp [ite_mul]

/-- Expand the positive lag transform using reciprocal, not star. -/
theorem profile_product (hω : IsPrimitiveRoot ω 26) (x : Time → ℂ) (k : Time) :
    profile ω x k =
      (∑ i : Time, character ω k i * x i) *
      (∑ j : Time, (character ω k j * x j)⁻¹) := by
  calc
    _ = ∑ j : Time, ∑ h : Time, character ω k h * (x (j+h) / x j) := by
      simp only [profile, transform, lag, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv (shiftBy j) _ _ ?_
      intro h
      change character ω k h * (x (j+h) / x j) =
        character ω k (j+h) * x (j+h) * (character ω k j * x j)⁻¹
      have he : character ω k (j+h) * character ω k (-j) = character ω k h := by
        rw [← joined hω, add_comm j h, add_assoc, add_neg_cancel, add_zero]
      rw [mul_inv_rev, negative hω, ← he, div_eq_mul_inv]
      ring

theorem paired_off (hω : IsPrimitiveRoot ω 26) (x y : Time → ℂ)
    (law : ∀ k : Time, profile ω x k + profile ω y k =
      (54 : ℂ) - (if k = 0 then 52 else 0)) (h : Time) (hh : h ≠ 0) :
    lag x h + lag y h = -2 := by
  apply mul_left_cancel₀ (show (26 : ℂ) ≠ 0 by norm_num)
  rw [mul_add, ← recover hω (lag x) h, ← recover hω (lag y) h,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ k : Time, character ω k (-h) * ((54 : ℂ) - (if k = 0 then 52 else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [← mul_add]
      exact congrArg (fun z => character ω k (-h) * z) (law k)
    _ = -52 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, orthogonal hω, ite_eq_right (neg_ne_zero.mpr hh)]
      simp [mul_ite, character]
    _ = _ := by norm_num

/-- Supply the two banks at one common frequency. All physical exponents
remain the signed sampleDigit of the original time slots. -/
theorem of_banks (hζ : IsPrimitiveRoot ζ 60) (hω : IsPrimitiveRoot ω 26)
    (Y : Digits)
    (law : ∀ (a : Fin 6) (k : Time),
      let f := fun (b : Bool) (j : Time) => (ζ ^ 10) ^ sampleDigit Y a b j
      let w := ω ^ k.val
      let score := fun b =>
        (∑ j : Time, w ^ j.val * f b j) * (∑ j : Time, (w ^ j.val * f b j)⁻¹)
      score false + score true = (54 : ℂ) - (if k = 0 then 52 else 0)) :
    Displayed.samples Y := by
  apply of_lags hζ Y
  intro a h hh
  refine paired_off hω _ _ ?_ h hh
  intro k
  rw [profile_product hω, profile_product hω]
  simp only [specialization hζ, character]
  exact law a k

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs
