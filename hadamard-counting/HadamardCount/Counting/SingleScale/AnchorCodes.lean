/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.SingleScaleRates
public import HadamardCount.Counting.CodeCountArithmetic

/-!
# Anchor codes and the single-scale estimate

An anchor code records at most `S` anchor indices and their rows (`AnchorCode`).
`anchorCodeFactor n b₀ R w` bounds the realizations of `G` with a given anchor code
using the projections of Step 2 of Theorem 3.3. `AnchorCodeEstimate` says that for
any `n`, `b₀ ≥ 1`, `R > 1` and `w > 0`, there is a map to anchor codes that records
the anchor rows. Each code has at most `anchorCodeFactor n b₀ R w` realizations of
`G` with squared Frobenius norm at most `n²`.
-/

public section

namespace HadamardCount.SingleScale
open BigOperators

/-- Codes that record at most `S` anchor indices, each with its row. -/
abbrev AnchorCode (n S : ℕ) :=
  Σ s : Fin (S+1), (Fin s.val → Fin n) × (Fin s.val → Fin n → ℤ)

/-- The squared Frobenius norm `∑ᵢⱼ |X i j|²`. -/
@[expose]
def natNormSq {t n : ℕ} (X : ZMat t n) : ℕ :=
  ∑ i : Fin t, ∑ j : Fin n, (X i j).natAbs^2

theorem natNormSq_cast {t n : ℕ} (X : ZMat t n) : (natNormSq X : ℤ) = Matrix.trace (rowGram X) :=
    by
  simp only [natNormSq,Nat.cast_sum,Nat.cast_pow,Matrix.trace,rowGram,Matrix.diag,Matrix.mul_apply,
    Matrix.transpose_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rcases Int.natAbs_eq (X i j) with h | h <;> nlinarith

/-- The projection bound `(3/2)^n exp(π σ² n² / R²) (b₀ C_ball^{b₀} (4 N_row + 2)^{b₀})^n`
for Step 2 of Theorem 3.3, with `σ = 10 (log n + 2)` and `N_row = ⌈R n⌉ + 1`. -/
@[expose]
noncomputable def anchorCodeFactor (n b₀ : ℕ) (R w : ℝ) : ℝ :=
  CodeCountArithmetic.anchorProjectionFactor n b₀ R w n

/-- The realizations of `G` with squared Frobenius norm at most `n²` whose anchor code
under `f` is `τ`. -/
@[expose]
def anchorCodeRealizations {n S : ℕ} (f : ZMat n n → AnchorCode n S) (G : ZMat n n)
    (τ : AnchorCode n S) : Set (ZMat n n) :=
  {X | natNormSq X ≤ n^2 ∧ rowGram X = G ∧ f X = τ}

/-- For all `n`, `b₀ ≥ 1`, `R > 1` and `w > 0`, some map `f` to anchor codes records the anchor
rows. Each code records at most `n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w)` indices.
The term `n / b₀` uses natural-number division. Each code has at most
`anchorCodeFactor n b₀ R w` realizations of `G` with squared Frobenius norm at most `n²`. -/
@[expose]
def AnchorCodeEstimate : Prop :=
  ∀ {n b₀ : ℕ} {R w : ℝ}, 1<R → 0<w → 1≤b₀ →
    ∃ f : ZMat n n → AnchorCode n (n/b₀+Nat.floor ((n:ℝ)*Real.log R/w)),
      (∀ (X : ZMat n n) (k : Fin (f X).1.val) (j : Fin n), (f X).2.2 k j = X ((f X).2.1 k) j) ∧
      ∀ (G : ZMat n n) τ, ((anchorCodeRealizations f G τ).ncard : ℝ) ≤ anchorCodeFactor n b₀ R w

end HadamardCount.SingleScale
