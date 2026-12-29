module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Order.Ring.Abs

public section

namespace BHP6.SignedBase

open Polynomial
open scoped Polynomial

/-- Coefficients need not be positive. It suffices to bound the *difference*
strictly by the base at each exponent. No factor of two is lost here. -/
theorem zero_of_small_digits {B : ℤ} {p : ℤ[X]}
    (small : ∀ n, |p.coeff n| < B) (zero : p.eval B = 0) : p = 0 := by
  obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot).2 (show p.IsRoot B from zero)
  have digit (n : ℕ) (hc : p.coeff n = -(B * q.coeff n)) : q.coeff n = 0 := by
    have h := small n
    rw [hc, abs_neg, abs_mul] at h
    by_contra hn
    have pos : (0 : ℤ) < |q.coeff n| := abs_pos.mpr hn
    have low : (1 : ℤ) ≤ |q.coeff n| := by omega
    have ge : |B| ≤ |B| * |q.coeff n| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left low (abs_nonneg B)
    exact (not_le_of_gt h) ((le_abs_self B).trans ge)
  have coeffZero (n : ℕ) : q.coeff n = 0 := by
    induction n with
    | zero =>
        apply digit
        rw [hq, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
    | succ n ih =>
        apply digit
        rw [hq, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, ih, zero_sub]
  have hz : q = 0 := by
    ext n
    rw [coeffZero, coeff_zero]
  rw [hq, hz, mul_zero]

/-- An equality at one integer replaces interpolation, provided the bound
is proved on the same original integer polynomials. -/
theorem unique_of_eval {B u v : ℤ} {p q : ℤ[X]}
    (hp : ∀ n, |p.coeff n| ≤ u) (hq : ∀ n, |q.coeff n| ≤ v)
    (hB : u + v < B) (he : p.eval B = q.eval B) : p = q := by
  apply sub_eq_zero.mp
  refine zero_of_small_digits (B := B) (fun n => ?_) ?_
  · rw [coeff_sub, sub_eq_add_neg]
    exact ((abs_add_le _ _).trans (add_le_add (hp n)
      (by rw [abs_neg]; exact hq n))).trans_lt hB
  · rw [eval_sub, he, sub_self]

end BHP6.SignedBase
