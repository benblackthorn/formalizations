module

public import RFT31P34Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P34

/-- The ordered banks at a shared frequency. The endpoint w=−1
uses the odd norm, despite having the same x=1 as w=1. -/
theorem power {z w t : ℂ} (hz : IsPrimitiveRoot z 6) (hw : w^26 = 1)
    (ht : t ≠ 0) :
    Adjacent.bank 4 false z w t * Adjacent.bank 4 false z⁻¹ w⁻¹ t⁻¹ +
    Adjacent.bank 4 true z w t * Adjacent.bank 4 true z⁻¹ w⁻¹ t⁻¹ =
      (54 : ℂ) - (if w = 1 then 52 else 0) := by
  rw [pooled hz w ht]
  have hs : (w^13-1)*(w^13+1) = 0 := by
    calc
      _ = w^26 - 1 := by ring
      _ = 0 := by rw [hw, sub_self]
  rcases mul_eq_zero.mp hs with e | o
  · have he := sub_eq_zero.mp e
    rw [even_norm hz he, P30.geom he]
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
    have pay := odd_norm hz hx
    simp only [neg_neg] at pay
    rw [pay, ite_eq_right hn]
    norm_num

theorem given_roots {ζ ω : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (hω : IsPrimitiveRoot ω 26) : Displayed.samples (X 4) := by
  apply of_banks hζ hω
  intro a k
  dsimp only
  have hz : IsPrimitiveRoot (ζ^10) 6 :=
    hζ.pow_of_dvd (p := 10) (by decide) (by decide)
  have nz := hz.ne_zero (by decide)
  have hw : (ω ^ k.val) ^ 26 = 1 := by
    rw [← pow_mul, Nat.mul_comm k.val, pow_mul, hω.pow_eq_one, one_pow]
  have ht : (ζ^10)^a.val ≠ 0 := pow_ne_zero _ nz
  have he : ω ^ k.val = 1 ↔ k = 0 := by
    constructor
    · intro h
      by_contra hk
      exact hω.pow_ne_one_of_pos_of_lt
        (fun e => hk ((ZMod.val_eq_zero k).mp e)) (ZMod.val_lt k) h
    · intro h
      rw [h, ZMod.val_zero, pow_zero]
  rw [Adjacent.forward nz 4 a false, Adjacent.reverse_bank nz 4 a false,
    Adjacent.forward nz 4 a true, Adjacent.reverse_bank nz 4 a true]
  simpa only [he] using power hz hw ht

/-- P34 is index 4 in the literal six-input file. -/
theorem completed : Displayed.samples (X 4) :=
  given_roots (Complex.isPrimitiveRoot_exp 60 (by decide))
    (Complex.isPrimitiveRoot_exp 26 (by decide))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P34
