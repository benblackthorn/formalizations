module

public import RFT31P31Products
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P31

/-- Both w = 1 and w = -1 have w² = 1. The latter has zero weight. -/
theorem weight {w : ℂ} (hw : w^26 = 1) :
    (2+w+w⁻¹)*P30.total (w^2) = if w = 1 then 52 else 0 := by
  have hx : (w^2)^13 = 1 := by rw [← pow_mul]; exact hw
  rw [P30.geom hx]
  by_cases h : w = 1
  · subst w
    norm_num
  rw [ite_eq_right h]
  by_cases e : w^2 = 1
  · have p : (w-1)*(w+1) = 0 := by
      calc
        _ = w^2-1 := by ring
        _ = 0 := by rw [e, sub_self]
    have n := (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr h)
    have hn : w = -1 := by
      calc
        _ = (w+1)-1 := by ring
        _ = -1 := by rw [n, zero_sub]
    rw [ite_eq_left e, hn]
    norm_num
  · rw [ite_eq_right e, mul_zero]

theorem power {z w t : ℂ} (hz : IsPrimitiveRoot z 6) (hw : w^26 = 1)
    (ht : t ≠ 0) :
    Adjacent.bank 1 false z w t * Adjacent.bank 1 false z⁻¹ w⁻¹ t⁻¹ +
    Adjacent.bank 1 true z w t * Adjacent.bank 1 true z⁻¹ w⁻¹ t⁻¹ =
      (54 : ℂ) - (if w = 1 then 52 else 0) := by
  have hx : (w^2)^13 = 1 := by rw [← pow_mul]; exact hw
  have hi : (w⁻¹)^26 = 1 := by rw [inv_pow, hw, inv_one]
  have hn : w ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 26 ≠ 0)] at hw
    exact zero_ne_one hw
  rw [from_A hz, from_A hz.inv, from_B hz hw, from_B hz.inv hi]
  simp only [inv_pow, inv_inv]
  rw [paired hz hx hn (pow_ne_zero 2 hn) ht, weight hw]

theorem given_roots {ζ ω : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (hω : IsPrimitiveRoot ω 26) : Displayed.samples (X 1) := by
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
  rw [Adjacent.forward nz 1 a false, Adjacent.reverse_bank nz 1 a false,
    Adjacent.forward nz 1 a true, Adjacent.reverse_bank nz 1 a true]
  simpa only [he] using power hz hw ht

/-- The second further input; the original two shores use one k throughout. -/
theorem completed : Displayed.samples (X 1) :=
  given_roots (Complex.isPrimitiveRoot_exp 60 (by decide))
    (Complex.isPrimitiveRoot_exp 26 (by decide))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P31
