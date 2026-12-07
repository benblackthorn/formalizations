/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Counting.Multiscale.IntegerCode
public import HadamardCount.Counting.PaddedPerRow
import HadamardCount.Counting.CodeCountArithmetic

/-!
# The multiscale bound of Theorem 3.1

The theorem `multiscale_bound` bounds `log max(1, H(n))` by `C n² / log(3n)`
for `n ≥ 2`. For every `K ≥ 1` and `1 ≤ t ≤ n`, it bounds
`log max(1, realizationCount t n G)` by `C₂(K) n² / log(3n)` for symmetric `G`
under the per-row cap. The logarithms are natural.

The proof pads a `t × n` realization to a square matrix with coded rows and applies
the multiscale count for coded rows at every order (`all_coded`).
-/

public section

namespace HadamardCount.Counting

open Real Matrix
open scoped Real

/-- For some `C > 0`, every `G` of every order `n` has at most `2^{C n² / log(n + 2)}`
realizations with coded rows. Small orders use the bound `2^{n²}`. -/
theorem all_coded :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ G : Matrix (Fin n) (Fin n) ℤ,
      (codedCount n G : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
  rcases Multiscale.IntegerCode.codedCount_le_large with ⟨C₀, hC₀_pos, N₀, -, hlarge⟩
  obtain ⟨C, hC, hall⟩ := CodeCountArithmetic.two_rpow_bound_all_orders
    (fun n (G : Matrix (Fin n) (Fin n) ℤ) => (codedCount n G : ℝ))
    (fun n => (Real.log ((n : ℝ) + 2))⁻¹)
    (fun n => inv_pos.2 (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    (fun n G => by exact_mod_cast codedCount_le_two_pow n G) hC₀_pos
    (fun n hn G => by simpa only [div_eq_mul_inv] using hlarge n hn G)
  exact ⟨C, hC, fun n G => by simpa only [div_eq_mul_inv] using hall n G⟩

/-- The second bound of Theorem 3.1, for every `n ≥ 1`. -/
theorem multiscale_per_row_bound : MultiscalePerRowBound := multiscalePerRowBound_of_coded all_coded

/-- Theorem 3.1 bounds `log max(1, H(n))` by `C n² / log(3n)` for `n ≥ 2`.
For every `K ≥ 1` and `1 ≤ t ≤ n`, it bounds `log max(1, realizationCount t n G)`
by `C₂(K) n² / log(3n)` for symmetric `G` under the per-row cap.
The logarithms are natural. -/
theorem multiscale_bound : MultiscaleBound :=
  multiscale_bound_of_multiscalePerRowBound multiscale_per_row_bound

end HadamardCount.Counting
