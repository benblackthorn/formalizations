/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.Multiscale.MultiscaleCounting
public import HadamardCount.Counting.CodedRows

/-!
# The multiscale count for square matrices with coded rows

Rows with an `n`-bit word of `FullRowCode` and squared norm at most `n` form a row
code, `codedRowCode`. The multiscale count `codeCount_le_large` then bounds the
realizations of `G` with coded rows by `2^{C n² / log(n + 2)}` for large `n`.
-/

public section

namespace HadamardCount.Multiscale.IntegerCode

open Counting SingleScale
open scoped RealInnerProductSpace

/-- Integer rows with an `n`-bit self-delimiting code and squared norm at most `n`. -/
@[expose, instance_reducible] noncomputable def codedRowCode (n : ℕ) : RowCode n where
  ok x := (∃ b, FullRowCode.decode b = x) ∧ ∑ j, ((x j : ℤ) : ℝ) ^ 2 ≤ (n : ℝ)
  encode := FullRowCode.encode
  decode := FullRowCode.decode
  roundtrip _ h := FullRowCode.roundtrip h.1
  norm_le x h := by
    rw [← real_inner_self_eq_norm_sq, rowVec_inner]
    simpa only [pow_two] using h.2

/-- For large `n`, every `G` has at most `2^{K n² / log(n + 2)}` realizations with coded
rows. -/
theorem codedCount_le_large :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ G : Matrix (Fin n) (Fin n) ℤ,
        (codedCount n G : ℝ) ≤
          (2 : ℝ) ^ (K * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
  obtain ⟨K, hK, N₀, hN₀, h⟩ := codeCount_le_large
  refine ⟨K, hK, N₀, hN₀, ?_⟩
  intro n hn G
  let := codedRowCode n
  exact h n hn G

end HadamardCount.Multiscale.IntegerCode
