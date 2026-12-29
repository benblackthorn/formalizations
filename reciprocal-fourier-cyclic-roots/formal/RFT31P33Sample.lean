module

public import RFT31P33Flip
import RFT31P30Sample
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P33

open NinthRoster Displayed

variable {z w : ℂ}

private theorem reverse_shift (hz : z ≠ 0) (hw : w^26 = 1) (a : Fin 6) (b : Bool) :
    (∑ j : Time, (w^j.val * z ^ sampleDigit (X 3) a b j)⁻¹) =
      (w^13)⁻¹ * P30.bank (!b) z⁻¹ w⁻¹ (w^13 * z^a.val)⁻¹ := by
  calc
    _ = ∑ j : Time, (w⁻¹)^j.val * (z⁻¹) ^ sampleDigit (X 3) a b j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [mul_inv_rev, inv_pow, inv_zpow, mul_comm]
    _ = _ := by
      rw [shifted (inv_ne_zero hz) (w := w⁻¹) (by rw [inv_pow, hw, inv_one])]
      simp only [inv_pow, mul_inv_rev]
      rw [mul_comm ((w^13)⁻¹) ((z^a.val)⁻¹)]

/-- The two factors carry the same frequency label and mutually inverse
signs. Only the inner P30 parameter picks up the frequency-dependent sign. -/
theorem shore (hz : z ≠ 0) (hw : w^26 = 1) (a : Fin 6) (b : Bool) :
    (∑ j : Time, w^j.val * z ^ sampleDigit (X 3) a b j) *
    (∑ j : Time, (w^j.val * z ^ sampleDigit (X 3) a b j)⁻¹) =
      P30.bank (!b) z w (w^13 * z^a.val) *
      P30.bank (!b) z⁻¹ w⁻¹ (w^13 * z^a.val)⁻¹ := by
  have hn : w^13 ≠ 0 := by
    have hs : w^13 * w^13 = 1 := by rw [← pow_add]; exact hw
    intro h
    rw [h, zero_mul] at hs
    exact zero_ne_one hs
  rw [shifted hz hw, reverse_shift hz hw, mul_mul_mul_comm,
    mul_inv_cancel₀ hn, one_mul]

theorem given_roots {ζ ω : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (hω : IsPrimitiveRoot ω 26) : Displayed.samples (X 3) := by
  apply of_banks hζ hω
  intro a k
  dsimp only
  have hz : IsPrimitiveRoot (ζ^10) 6 :=
    hζ.pow_of_dvd (p := 10) (by decide) (by decide)
  have nz := hz.ne_zero (by decide)
  have hw : (ω ^ k.val) ^ 26 = 1 := by
    rw [← pow_mul, Nat.mul_comm k.val, pow_mul, hω.pow_eq_one, one_pow]
  have ht : (ω ^ k.val)^13 * (ζ^10)^a.val ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (hω.ne_zero (by decide)))) (pow_ne_zero _ nz)
  have he : ω ^ k.val = 1 ↔ k = 0 := by
    constructor
    · intro h
      by_contra hk
      exact hω.pow_ne_one_of_pos_of_lt
        (fun e => hk ((ZMod.val_eq_zero k).mp e)) (ZMod.val_lt k) h
    · intro h
      rw [h, ZMod.val_zero, pow_zero]
  rw [shore nz hw a false, shore nz hw a true, add_comm]
  have hp := P30.power hz hw ht
  simp only [he] at hp
  exact hp

/-- The fourth further input, at all signed sample digits and all nonzero lags. -/
theorem completed : Displayed.samples (X 3) :=
  given_roots (Complex.isPrimitiveRoot_exp 60 (by decide))
    (Complex.isPrimitiveRoot_exp 26 (by decide))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P33
