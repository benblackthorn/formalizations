/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.RowsFromSquare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Square sign realizations from the count of sign matrices

The bound `2^{C n² / log(n + 2)}` on the number of `n × n` sign realizations of `G` gives
`SquareSignRealizationBound` (`square_sign_realization_bound_of_count`).
-/

public section

namespace HadamardCount.Counting

private theorem toNatLog {a : ℕ} {u : ℝ} (h0 : 0≤u) (h : (a:ℝ) ≤ (2:ℝ)^u) :
    logCount a ≤ Real.log 2*u := by
  calc logCount a ≤ Real.log ((2:ℝ)^u) := Real.log_le_log
         (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
         (max_le (Real.one_le_rpow (by norm_num) h0) h)
       _ = _ := by rw [Real.log_rpow (by norm_num : 0<(2:ℝ))]; ring

/-- The bound `|sign realizations of G| ≤ 2^{C n² / log(n + 2)}` for every `n` and every `G`
of order `n` gives `SquareSignRealizationBound` with the constant `2 log 2 · C`. -/
theorem square_sign_realization_bound_of_count (H : ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, ∀ G : ZMat n n,
    ((signRealizations n n G).ncard:ℝ) ≤ (2:ℝ) ^
      (C*(n:ℝ)^2/Real.log ((n:ℝ)+2))) : SquareSignRealizationBound := by
  obtain ⟨C,hC,H⟩ := H
  refine ⟨2*Real.log 2*C,by positivity,?_⟩
  intro n hn G
  have hnr : (1:ℝ)≤n := by exact_mod_cast hn
  have hl : 0<Real.log ((n:ℝ)+2) := Real.log_pos (by linarith)
  have hm : 0<Real.log (3*(n:ℝ)) := Real.log_pos (by linarith)
  have hrat : Real.log (3*(n:ℝ)) ≤ 2*Real.log ((n:ℝ)+2) := by
    calc _ ≤ Real.log (((n:ℝ)+2)^2) :=
      Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (n:ℝ)])
         _ = _ := by rw [Real.log_pow]; norm_num
  apply (toNatLog (div_nonneg (mul_nonneg hC.le (sq_nonneg _)) hl.le) (H n G)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ hl hm]
  calc
    _ ≤ (Real.log 2*(C*(n:ℝ)^2))*(2*Real.log ((n:ℝ)+2)) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = _ := by ring

end HadamardCount.Counting
