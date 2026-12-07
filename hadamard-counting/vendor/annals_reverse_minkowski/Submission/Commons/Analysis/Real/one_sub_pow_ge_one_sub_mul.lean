-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.Ineq

@[expose] public section

namespace Commons.Analysis.Real

theorem one_sub_pow_ge_one_sub_mul (x : ℝ) (r : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (r : ℝ) * x ≤ (1 - x) ^ r := by
  have _hx0 : 0 ≤ x := hx0
  have hx2 : -2 ≤ -x := by
    exact neg_le_neg (hx1.trans (by norm_num : (1 : ℝ) ≤ 2))
  simpa [sub_eq_add_neg] using (one_add_mul_le_pow hx2 r)

end Commons.Analysis.Real
