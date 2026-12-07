/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.SingleScaleRates

/-!
# The sign bound of Theorem 3.3 from the per-row bound

A sign realization of `G` has `G i i = n`, so `G` meets the per-row cap for every `K ≥ 1`.
If the sign realization set is empty, `log max(1, count)` is zero. The bound then
follows from `C ≥ 0` and the nonnegativity of the rate.
-/

public section

namespace HadamardCount.Counting

theorem singleScaleRate_nonneg (n : ℕ) : 0 ≤ singleScaleRate n := by
  have hw : 1 ≤ Real.log (3+(n:ℝ)) :=
    log_three_gt_one.le.trans (Real.log_le_log (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg hw)) (zero_le_one.trans hw)

/-- Let `K ≥ 1` and `C ≥ 0`. Assume that the per-row cap for `K` implies
`log max(1, |𝒜(G; t, n)|) ≤ C n² log log(3 + n) / log(3 + n)`. The same bound holds
for `log max(1, count)` of the sign realizations of `G`. -/
theorem signLog_of_rowBound {n t : ℕ} {K C : ℝ} (hK : 1≤K) (hC : 0≤C)
    (G : ZMat t t)
    (hrow : PerRowCap n G K → logCount (realizationCount t n G) ≤ C * singleScaleRate n) :
    logCount (signRealizations t n G).ncard ≤ C*singleScaleRate n := by
  by_cases hn : (signRealizations t n G).Nonempty
  · obtain ⟨A,hA⟩ := hn
    have hdiag (i : Fin t) : G i i = (n:ℤ) := by
      rw [←hA.1,rowGram_diag]
      have hj (j : Fin n) : A i j ^ 2 = 1 := by rcases hA.2 i j with h | h <;> rw [h] <;> norm_num
      simp [hj]
    apply le_trans _ (hrow (fun i => by
      rw [hdiag,Int.cast_natCast]
      have h : 1≤K^2 := by nlinarith [sq_nonneg (K-1)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)))
    apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    apply max_le_max_left
    exact_mod_cast Set.ncard_le_ncard (show signRealizations t n G ⊆ realizations t n G by
      intro X hx; exact hx.1) (realizations_finite ..)
  · have he := Set.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Set.ncard_empty,logCount,Nat.cast_zero,max_eq_left zero_le_one,Real.log_one]
    exact mul_nonneg hC (singleScaleRate_nonneg n)

end HadamardCount.Counting
