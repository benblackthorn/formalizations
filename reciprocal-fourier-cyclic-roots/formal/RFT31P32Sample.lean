module

public import RFT31P32Rows
import RFT31P31Sample
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P32

private theorem strip {w : ℂ} (hw : w ≠ 0) (a b : ℂ) :
    w*a * (w⁻¹*b) = a*b := by
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hw, one_mul]

/-- No relabelling of k: pair letters at w, but use the polynomial identity
at the independent arguments x², w⁻¹, x⁸ and −t, where x = w². -/
theorem power {z w t : ℂ} (hz : IsPrimitiveRoot z 6) (hw : w^26 = 1)
    (ht : t ≠ 0) :
    Adjacent.bank 2 false z w t * Adjacent.bank 2 false z⁻¹ w⁻¹ t⁻¹ +
    Adjacent.bank 2 true z w t * Adjacent.bank 2 true z⁻¹ w⁻¹ t⁻¹ =
      (54 : ℂ) - (if w = 1 then 52 else 0) := by
  have hn : w ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 26 ≠ 0)] at hw
    exact zero_ne_one hw
  have hx : (w^2)^13 = 1 := by rw [← pow_mul]; exact hw
  have hi : ((w⁻¹)^2)^13 = 1 := by simp only [inv_pow, hx, inv_one]
  have hy : ((w^2)^2)^13 = 1 := by
    rw [← pow_mul (w^2) 2 13, Nat.mul_comm 2 13, pow_mul, hx, one_pow]
  have reduction := P31.paired hz hy (inv_ne_zero hn)
    (pow_ne_zero 8 (pow_ne_zero 2 hn)) (neg_ne_zero.mpr ht)
  rw [inv_inv, same_total hx, show (2:ℂ)+w⁻¹+w = 2+w+w⁻¹ by ring, P31.weight hw] at reduction
  rw [read_A hz hx hn ht, read_A hz.inv hi (inv_ne_zero hn) (inv_ne_zero ht),
    read_B hz hx hn t, read_B hz.inv hi (inv_ne_zero hn) t⁻¹]
  simp only [inv_pow, ← invert_minus ht, inv_inv, strip hn]
  exact reduction

theorem given_roots {ζ ω : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (hω : IsPrimitiveRoot ω 26) : Displayed.samples (X 2) := by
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
  rw [Adjacent.forward nz 2 a false, Adjacent.reverse_bank nz 2 a false,
    Adjacent.forward nz 2 a true, Adjacent.reverse_bank nz 2 a true]
  simpa only [he] using power hz hw ht

/-- P32 is index 2 in the literal six-input file. -/
theorem completed : Displayed.samples (X 2) :=
  given_roots (Complex.isPrimitiveRoot_exp 60 (by decide))
    (Complex.isPrimitiveRoot_exp 26 (by decide))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P32
