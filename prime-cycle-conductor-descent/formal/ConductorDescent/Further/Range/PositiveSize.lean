module

public import ConductorDescent.Further.Range.Counts
import Mathlib.Tactic.Linarith

/-!
# The number and length of the positive blocks

If the exceptional cycle can fit at all there are at least
three blocks. A common prime larger than p leaves space for
at most p−4 directions before adding singleton products.
-/

public section

namespace ConductorDescent.Further.Range

variable {H p q r j h : ℕ}

private theorem three (lo : 11 ≤ p) (near : p ≤ 2 * pairs h + 5) : 3 ≤ h := by
  by_contra! bad
  have cap : pairs h ≤ 2 := pairs_mono (show h ≤ 2 by omega)
  omega

theorem spare (lo : 11 ≤ p) (small : InPrimaryRange p (h * r + 2))
    (gap : p + 2 ≤ r) : 2 * pairs h + 5 ≤ p := by
  by_contra! bad
  have high := three lo bad.le
  have lt : p ≤ 2 * h * (h - 1) + 4 := by
    unfold pairs at bad
    rw [mul_assoc]
    omega
  have cap : (p : ℤ) ≤ 2 * h * (h - 1 : ℤ) + 4 := by
    zify [show 1 ≤ h by omega] at lt
    exact lt
  let D := (h : ℤ) * ((r : ℤ) - p) + 2
  have step : 2 * (h : ℤ) + 2 ≤ D := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left
      (show (2 : ℤ) ≤ (r : ℤ) - p by omega) (Int.natCast_nonneg h)]
  have slack : 2 * (2 * (h : ℤ) - 1) * D <
      ((p : ℤ) - 2 * h * (h - 1 : ℤ)) * p := by
    apply lt_of_mul_lt_mul_right _ (show (0 : ℤ) ≤ p by omega)
    unfold InPrimaryRange at small
    push_cast at small
    unfold D
    nlinarith only [small, sq_nonneg ((h : ℤ) * ((r : ℤ) - p) + 2)]
  nlinarith only [slack, mul_le_mul_of_nonneg_left step
      (show 0 ≤ 2 * (2 * (h : ℤ) - 1) by omega),
    mul_le_mul_of_nonneg_right cap (Int.natCast_nonneg p), cap, high]

theorem many_blocks (pp : p.Prime) (lo : 11 ≤ p) (small : InPrimaryRange p (h * p + 2))
    (eq : 2 * pairs h + 1 = p) : 5 ≤ h := by
  have lower := three lo (by omega : p ≤ 2 * pairs h + 5)
  by_contra! bad
  rcases (show h = 3 ∨ h = 4 by omega) with e | e
  · subst h
    rw [← eq] at small
    exact (by unfold InPrimaryRange; decide : ¬ InPrimaryRange 13 (3 * 13 + 2)) small
  subst h
  rw [← eq] at pp
  exact (by decide : ¬ Nat.Prime 25) pp


end ConductorDescent.Further.Range
