/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.CodeCountArithmetic

/-!
# The scalar bound for the single-scale count under the trace cap

The scalar bound of `CodeCountArithmetic` with `rowScale = n`, the row radius of the
count under the trace cap.
-/

public section

namespace HadamardCount.SingleScale
open Real Matrix
open scoped Real BigOperators

/-- For large `n`, with the choices of Step 1 of the proof of Theorem 3.3 and row radius
`R n`, the number of anchor codes times the bounds for the remaining rows is at most
`2^{1000 n² ℓ / L}`. -/
theorem code_scalar_bound {n : ℕ} {b₀ S : ℕ}
    (hn_ge : 1000 ≤ n)
    (hL_ge : 1000 ≤ Real.log ((n : ℝ) + 3))
    (hℓ_ge : 1000 ≤ Real.log (Real.log ((n : ℝ) + 3)))
    (hL_div : 20 * Real.log (Real.log ((n : ℝ) + 3)) ≤ Real.log ((n : ℝ) + 3))
    (hL_rpow : Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (1 / 12 : ℝ))
    (hb₀_def : b₀ = Nat.floor (Real.log ((n : ℝ) + 3) /
      (10 * Real.log (Real.log ((n : ℝ) + 3)))))
    (hS_def : S = n / b₀ + Nat.floor ((n : ℝ) * Real.log ((Real.log ((n : ℝ) + 3)) ^ 2) /
      (Real.log ((n : ℝ) + 3) / 10))) :
    let L := Real.log ((n : ℝ) + 3)
    let ℓ := Real.log L
    let R := L ^ 2
    let w := L / 10
    (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S *
      CodeCountArithmetic.anchorProjectionFactor n b₀ R w n ≤
      (2 : ℝ) ^ (1000 * (n : ℝ) ^ 2 * ℓ / L) := by
  exact HadamardCount.CodeCountArithmetic.large_n_arith_bound (n : ℝ)
    (Nat.cast_nonneg n) le_rfl hn_ge hL_ge hℓ_ge hL_div hL_rpow hb₀_def hS_def

end HadamardCount.SingleScale
