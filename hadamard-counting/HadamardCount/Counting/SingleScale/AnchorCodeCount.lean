/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.CodeCount
public import HadamardCount.Counting.SingleScale.AnchorCodes

/-!
# The single-scale count for one anchor code

`anchorCode` records the anchor indices that the greedy rule selects and the anchor
rows. For square matrices whose rows have total squared norm at most `n²`
(`TraceCapNorm`), `anchorCode_realizations_ncard_le` bounds the realizations of `G`
with a given anchor code using the projections of Step 2 of Theorem 3.3. The rows have
norm at most `n`, so the row radius is `R n`.
-/

public section

namespace HadamardCount.SingleScale
open Counting Real Matrix
open scoped Real BigOperators

/-- The anchor rows that an anchor code records. -/
@[expose]
def anchorRows {n S : ℕ} (τ : AnchorCode n S) : List (Fin n → ℤ) :=
  List.ofFn τ.2.2

/-- The anchor code of `X`: the anchor indices of the greedy rule and the anchor rows. -/
@[expose]
noncomputable def anchorCode {n : ℕ} (R w : ℝ) (b₀ : ℕ)
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀) (X : ZMat n n) :
    AnchorCode n (n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w)) :=
  let idxs := greedyAnchors hR w b₀ X
  ⟨⟨idxs.length, Nat.lt_succ_of_le (greedyAnchors_length_le hR hw hb₀ X)⟩,
    (fun k => idxs.get k, fun k => X (idxs.get k))⟩

theorem anchorRows_anchorCode {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀) (X : ZMat n n) :
    anchorRows (anchorCode R w b₀ hR hw hb₀ X) =
      (greedyAnchors hR w b₀ X).map (fun i j => X i j) := by
  unfold anchorRows anchorCode
  dsimp only
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [List.getElem_ofFn, List.getElem_map]
    rfl

theorem row_at_anchorCode_eq {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀) {X : ZMat n n}
    {τ : AnchorCode n (n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w))}
    (h : anchorCode R w b₀ hR hw hb₀ X = τ) (k : Fin τ.1.val) :
    τ.2.2 k = (fun j => X (τ.2.1 k) j) := by
  subst τ
  rfl

/-- The rows of `X` have total squared norm at most `n²`. -/
@[expose]
def TraceCapNorm {n : ℕ} (X : ZMat n n) : Prop :=
  ∑ i, ‖rowVec (fun j => X i j)‖ ^ 2 ≤ (n : ℝ)^2

/-- A realization of `G` with `tr G ≤ n²` has total squared norm at most `n²`. -/
theorem traceCapNorm_of_trace {n : ℕ} {G : ZMat n n} {X : ZMat n n}
    (hX : X ∈ realizations n n G) (htrace : ((Matrix.trace G : ℤ) : ℝ) ≤ (n : ℝ)^2) :
    TraceCapNorm X := by
  change rowGram X = G at hX
  subst G
  change (∑ i, ‖rowVec (fun j => X i j)‖ ^ 2) ≤ (n : ℝ)^2
  calc
    _ = ∑ i, ((rowGram X i i : ℤ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←real_inner_self_eq_norm_sq, rowVec_inner, Counting.rowGram_diag]
      push_cast
      simp only [pow_two]
    _ = ((Matrix.trace (rowGram X) : ℤ) : ℝ) := by
      change _ = ((∑ i, rowGram X i i : ℤ) : ℝ)
      simp
    _ ≤ _ := htrace

/-- The realizations of `G` with total squared norm at most `n²` and anchor code `τ` form a
finite set with at most `(3/2)^n exp(π σ² n² / R²) (b₀ C_ball^{b₀} (4 N_row + 2)^{b₀})^n`
elements, where `N_row = ⌈R n⌉ + 1`. -/
theorem anchorCode_realizations_ncard_le {n : ℕ} {R w : ℝ} {b₀ : ℕ}
    (hR : 1 < R) (hw : 0 < w) (hb₀ : 1 ≤ b₀)
    (G : Matrix (Fin n) (Fin n) ℤ)
    (τ : AnchorCode n (n / b₀ + Nat.floor ((n : ℝ) * Real.log R / w))) :
    let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
      {X | TraceCapNorm X ∧ X * Xᵀ = G ∧
        anchorCode R w b₀ hR hw hb₀ X = τ}
    sameCode.Finite ∧
    (sameCode.ncard : ℝ) ≤ anchorCodeFactor n b₀ R w := by
  dsimp only
  let sameCode : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {X | TraceCapNorm X ∧ X * Xᵀ = G ∧ anchorCode R w b₀ hR hw hb₀ X = τ}
  have hfinite : sameCode.Finite :=
    (Counting.realizations_finite n n G).subset (fun _ hX => hX.2.1)
  refine ⟨hfinite, fixed_gram_realizations_ncard_le hR hw hb₀ G sameCode
    τ.2.1 τ.2.2 (fun _ hX => hX.2.1) ?_ ?_ (fun _ hX => hX.1) ?_⟩
  · intro X hX k
    exact row_at_anchorCode_eq hR hw hb₀ hX.2.2 k
  · intro X hX
    change anchorRows τ = _
    rw [← hX.2.2]
    exact anchorRows_anchorCode hR hw hb₀ X
  · intro X hX i
    refine (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp ?_
    exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖rowVec (fun j => X k j)‖)
      (Finset.mem_univ i)).trans hX.1

end HadamardCount.SingleScale
