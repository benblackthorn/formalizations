/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.CountingRealizations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Change of base and order in the coded count

For `N = c n`, `n ≥ 1`, `c ≥ 5` and `C ≥ 0`, a bound `a ≤ 2^{C N² / log(N + 2)}`
gives `log max(1, a) ≤ (log 2 · C c²) n² / log(3n)`. The count `a` can be zero.
-/

public section

namespace HadamardCount.Counting

/-- If `a ≤ 2^{C N² / log(N + 2)}` with `N = c n`, `n ≥ 1`, `c ≥ 5` and `C ≥ 0`, then
`log max(1, a) ≤ (log 2 · C c²) n² / log(3n)`. -/
theorem logCount_coded_linear_padding {a n N c : ℕ} {C : ℝ}
    (hn : 1 ≤ n) (hc : 5 ≤ c) (hN : N = c * n) (hC : 0 ≤ C)
    (hb : (a : ℝ) ≤ (2 : ℝ) ^ (C * (N : ℝ)^2 / Real.log ((N : ℝ) + 2))) :
    logCount a ≤ (Real.log 2 * C * (c : ℝ)^2) * (n : ℝ)^2 / Real.log (3 * (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcR : (5 : ℝ) ≤ c := by exact_mod_cast hc
  have hNR : (N : ℝ) = (c : ℝ) * n := by exact_mod_cast hN
  have hnlog : 0 < Real.log (3*(n : ℝ)) := Real.log_pos (by linarith)
  have hlog : Real.log (3*(n : ℝ)) ≤ Real.log ((N : ℝ)+2) := by
    apply Real.log_le_log (by linarith)
    rw [hNR]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcR) (Nat.cast_nonneg (α := ℝ) n)]
  have hNL : 0 < Real.log ((N : ℝ)+2) := hnlog.trans_le hlog
  let e : ℝ := C * (N : ℝ)^2 / Real.log ((N : ℝ)+2)
  have he : 0 ≤ e := div_nonneg (mul_nonneg hC (sq_nonneg _)) hNL.le
  calc
    logCount a ≤ Real.log ((2 : ℝ)^e) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (max_le (Real.one_le_rpow (by norm_num) he) hb)
    _ = (Real.log 2 * C * (N : ℝ)^2) / Real.log ((N : ℝ)+2) := by
      rw [Real.log_rpow (by norm_num : 0 < (2 : ℝ))]
      dsimp [e]
      ring
    _ ≤ (Real.log 2 * C * (N : ℝ)^2) / Real.log (3*(n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hnlog hlog
    _ = (Real.log 2 * C * (c : ℝ)^2) * (n : ℝ)^2 / Real.log (3*(n : ℝ)) := by
      rw [hNR]
      ring

end HadamardCount.Counting
