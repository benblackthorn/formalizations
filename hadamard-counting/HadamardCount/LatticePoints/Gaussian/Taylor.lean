/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Taylor remainder of the complex exponential

The remainder after `q` terms of the Taylor series of `e^z` is at most `e^{2|z|}/2^q`, for
every complex `z`. `taylorCharacter q x` is the sum of the first `q` terms of the Taylor
series of `e^{ix}`.
-/

public section

noncomputable section
open scoped BigOperators

namespace HadamardCount.LatticePoints

/-- `|e^z - ∑_{j<q} z^j/j!| ≤ e^{2|z|}/2^q` for every complex `z`. -/
theorem complex_exp_dyadic_remainder (z : ℂ) (q : ℕ) :
    ‖Complex.exp z - ∑ j ∈ Finset.range q, z^j / j.factorial‖ ≤
      Real.exp (2*‖z‖)/(2:ℝ)^q := by
  let x := ‖z‖
  have hx : 0 ≤ x := norm_nonneg _
  have h (s : ℝ) := (hasSum_nat_add_iff' q).mpr
    (Real.exp_eq_exp_ℝ.symm ▸ NormedSpace.expSeries_div_hasSum_exp s)
  have hl (i : ℕ) :
      x^(i+q)/(i+q).factorial ≤ ((2*x)^(i+q)/(i+q).factorial)/(2:ℝ)^q := by
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^q)).mpr
    rw [mul_pow]
    rw [div_mul_eq_mul_div, mul_comm (x^(i+q)) ((2:ℝ)^q)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (Nat.le_add_left q i))
      (pow_nonneg hx _)) (by positivity)
  have ht := hasSum_le hl (h x) ((h (2*x)).div_const ((2:ℝ)^q))
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z q).trans (ht.trans ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => by positivity)

/-- The sum of the first `q` terms of the Taylor series of `e^{ix}`. -/
@[expose]
def taylorCharacter (q : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range q, ((x:ℂ)*Complex.I)^j / j.factorial

end HadamardCount.LatticePoints
