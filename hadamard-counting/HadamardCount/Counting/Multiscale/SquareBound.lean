/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
import HadamardCount.Counting.CodeCountArithmetic
import HadamardCount.Counting.Multiscale.MultiscaleCounting

/-!
# Square sign realizations and Hadamard matrices at dyadic scales

For every `n` and every `G`, at most `2^{C n² / log(n + 2)}` sign matrices `X` of size
`n × n` satisfy `X Xᵀ = G` (`square_sign_realization_count_le`), by the multiscale count
for large `n` and the bound `2^{n²}` for small `n`. So `H(n) ≤ 2^{C n² / log(n + 2)}` for
every `n`, and `H(n) ≤ 2^{C n² / log n}` for `n ≥ 2`.
-/

public section

namespace HadamardCount

open Real Matrix
open Multiscale
open scoped Real

section SquareBound

/-- For every `n` and every `G`, at most `2^{C n² / log(n + 2)}` sign matrices `X` of size
`n × n` satisfy `X Xᵀ = G`. -/
theorem square_sign_realization_count_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ G : Matrix (Fin n) (Fin n) ℤ,
      ((signRealizations n n G).ncard : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
  rcases square_sign_realization_count_le_large with ⟨C₀, hC₀_pos, N₀, -, hlarge⟩
  obtain ⟨C, hC, hall⟩ := CodeCountArithmetic.two_rpow_bound_all_orders
    (fun n (G : Matrix (Fin n) (Fin n) ℤ) => ((signRealizations n n G).ncard : ℝ))
    (fun n => (Real.log ((n : ℝ) + 2))⁻¹)
    (fun n => inv_pos.2 (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    (fun n G => by exact_mod_cast signRealizations_ncard_le n n G) hC₀_pos
    (fun n hn G => by simpa only [div_eq_mul_inv] using hlarge n hn G)
  exact ⟨C, hC, fun n G => by simpa only [div_eq_mul_inv] using hall n G⟩

/-- `H(n) ≤ 2^{C n² / log(n + 2)}` for every `n`. -/
theorem hadamardCount_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (HadamardCount.hadamardCount n : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
  rcases square_sign_realization_count_le with ⟨C, hC_pos, hbound⟩
  refine ⟨C, hC_pos, fun n => ?_⟩
  rw [hadamardCount_eq_ncard_signRealizations]
  exact hbound n ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))

/-- `H(n) ≤ 2^{C n² / log n}` for every `n ≥ 2`. -/
theorem hadamardCount_le_of_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (HadamardCount.hadamardCount n : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
  rcases hadamardCount_le with ⟨C₀, hC₀_pos, hbound⟩
  refine ⟨2 * C₀, by linarith, fun n hn => ?_⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogn2_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have hsq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hexp_le : C₀ * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2) ≤
      (2 * C₀) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ hlogn2_pos hlogn_pos]
    calc C₀ * (n : ℝ) ^ 2 * Real.log (n : ℝ)
        ≤ C₀ * (n : ℝ) ^ 2 * Real.log (n : ℝ) := le_rfl
      _ = (2 * C₀) * (n : ℝ) ^ 2 * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ (2 * C₀) * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) := by
          have hhalf : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
            have hm := Real.log_le_log (by linarith) (by linarith : (n : ℝ) ≤ (n : ℝ) + 2)
            linarith
          exact mul_le_mul_of_nonneg_left hhalf (by positivity)
  exact le_trans (hbound n) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)

end SquareBound

end HadamardCount
