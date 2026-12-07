/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A logarithmic bound for binomial coefficients

For `d > 0`, `log binom(n + d, d) ≤ d(1 + log(1 + n/d))`. The binomial coefficient counts
the monomials of degree at most `d` in `n` variables.
-/

public section

noncomputable section

namespace HadamardCount.LatticePoints

/-- For `d > 0`, `log binom(n + d, d) ≤ d(1 + log(1 + n/d))`, from
`binom(n + d, d) ≤ (n + d)^d/d!` and `d^d/d! ≤ e^d`. -/
theorem log_choose_add_le (n d : ℕ) (hd : 0 < d) :
    Real.log (((n+d).choose d : ℕ) : ℝ) ≤ d*(1+Real.log (1+(n:ℝ)/d)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (((n+d).choose d : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ n+d)
  have h := Nat.choose_le_pow_div (α := ℝ) d (n+d)
  have H : (((n+d).choose d : ℕ):ℝ) ≤ (1+(n:ℝ)/d)^d * Real.exp d := by
    calc _ ≤ ((n+d : ℕ):ℝ)^d / (d.factorial:ℝ) := h
      _ = (1+(n:ℝ)/d)^d * ((d:ℝ)^d / (d.factorial:ℝ)) := by
        rw [show 1+(n:ℝ)/d = ((n+d : ℕ):ℝ)/(d:ℝ) by push_cast; field_simp; ring]
        rw [div_pow, div_mul_div_comm]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (d:ℝ) hd'.le d)
        (by positivity)
  have L := Real.log_le_log hp H
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at L
  linarith

end HadamardCount.LatticePoints
