module

public import RFT31P30Products
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30

/-- The sign is forced by w¹³. At w = 1 the answer is 2; w = -1 lies
on the odd sheet and still pays 54, even though its x is again 1. -/
theorem power {z w t : ℂ} (hz : IsPrimitiveRoot z 6) (hw : w^26 = 1)
    (ht : t ≠ 0) :
    bank false z w t * bank false z⁻¹ w⁻¹ t⁻¹ +
    bank true z w t * bank true z⁻¹ w⁻¹ t⁻¹ =
      (54 : ℂ) - (if w = 1 then 52 else 0) := by
  have hs : (w^13-1)*(w^13+1) = 0 := by
    calc
      _ = w^26 - 1 := by ring
      _ = 0 := by rw [hw, sub_self]
  rcases mul_eq_zero.mp hs with e | o
  · have he := sub_eq_zero.mp e
    rw [even_product hz he ht, geom he]
    by_cases h : w = 1 <;> norm_num [h]
  · have ho : w^13 = -1 := by
      calc
        _ = (w^13+1)-1 := by ring
        _ = -1 := by rw [o, zero_sub]
    have hn : w ≠ 1 := by
      intro h
      rw [h, one_pow] at ho
      norm_num at ho
    have hx : (-w)^13 = 1 := by
      rw [show (-w)^13 = -(w^13) by ring, ho, neg_neg]
    have ho' := odd_product hz hx ht
    simp only [neg_neg] at ho'
    rw [ho', ite_eq_right hn, sub_zero]

/-- Apply the original paired bank identity at every signed sample.
There is no choice of an independent frequency for the second shore. -/
theorem given_roots {ζ ω : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (hω : IsPrimitiveRoot ω 26) : Displayed.samples (X 0) := by
  apply via_banks hζ hω
  intro a k
  dsimp only
  have hz : IsPrimitiveRoot ((ζ^5)^2) 6 := by
    rw [← pow_mul]
    exact hζ.pow_of_dvd (p := 10) (by decide) (by decide)
  have hw : (ω ^ k.val) ^ 26 = 1 := by
    rw [← pow_mul, Nat.mul_comm k.val, pow_mul, hω.pow_eq_one, one_pow]
  have ht : ((ζ^5)^2)^a.val ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have he : ω ^ k.val = 1 ↔ k = 0 := by
    constructor
    · intro h
      by_contra hk
      exact hω.pow_ne_one_of_pos_of_lt
        (fun e => hk ((ZMod.val_eq_zero k).mp e)) (ZMod.val_lt k) h
    · intro h
      rw [h, ZMod.val_zero, pow_zero]
  simpa only [he] using power hz hw ht

/-- The first further input, without an external sample or spectrum premise. -/
theorem completed : Displayed.samples (X 0) :=
  given_roots (Complex.isPrimitiveRoot_exp 60 (by decide))
    (Complex.isPrimitiveRoot_exp 26 (by decide))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P30
