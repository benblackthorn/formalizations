/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.SparseCode
public import HadamardCount.Counting.SingleScale.AnchorUnion

/-!
# Anchor codes under the trace cap

For a square integer matrix with squared Frobenius norm at most `n²`, one sparse
table of the entries of absolute value above `h` and a letter in `[-h, h]` for each
anchor entry record the anchor indices and rows (`AnchorCodeTraceCap`, `unpack`).
With `AnchorCodeEstimate`, this bounds `|𝒜(G; n, n)|` when `tr G ≤ n²`
(`traceCap_at_scale`).
-/

public section

namespace HadamardCount.SingleScale
open scoped BigOperators
/-- A sparse table with `n² / (h + 1)²` places, and a record of at most `S` anchor indices
with their rows in letters for `[-h, h]`. -/
abbrev AnchorCodeTraceCap (n S h : ℕ) :=
  SparseTable n (n^2/(h+1)^2) × AnchorCodeInFull n S (Letter h)

/-- The anchor code that a table and a record give: each anchor entry is read from the
table if the table has it, and from its letter otherwise. -/
@[expose]
noncomputable def unpack {n S h : ℕ} (k : AnchorCodeTraceCap n S h) : AnchorCode n S :=
  let T := k.1
  let τ := k.2
  ⟨τ.1,τ.2.1,fun i j => read h T (τ.2.1 i,j) (τ.2.2 i j)⟩

/-- For a matrix with squared Frobenius norm at most `n²`, every anchor code that records its
rows comes from a table and a record. -/
theorem pack_exists {n S h : ℕ} (X : ZMat n n) (hx : natNormSq X ≤ n^2)
    (τ : AnchorCode n S) (hlit : ∀ i j, τ.2.2 i j = X (τ.2.1 i) j) :
    ∃ k : AnchorCodeTraceCap n S h, τ = unpack k := by
  rcases τ with ⟨s,lb,a⟩
  refine ⟨⟨sparseTable h X,⟨s,lb,fun i j => put h (X (lb i) j)⟩⟩,?_⟩
  have he : a = fun i j => read h (sparseTable h X) (lb i,j) (put h (X (lb i) j)) := by
    funext i j; exact (hlit i j).trans (recover hx (lb i,j)).symm
  cases he; rfl

/-- There are `(n² (2n + 1) + 1)^m` tables with `m` places. -/
theorem sparseTable_card (n m : ℕ) :
    Fintype.card (SparseTable n m) = (sparseTablePlaceChoices n) ^ m := by
  simp [SparseTable,Pos,Letter,sparseTablePlaceChoices,Fintype.card_option,Nat.mul_assoc]

/-- Under `AnchorCodeEstimate` and `tr G ≤ n²`, `|𝒜(G; n, n)|` is at most
`(S + 1) (n (2h + 1)^n)^S (n² (2n + 1) + 1)^{n²/(h+1)²} · anchorCodeFactor n b₀ R w`. -/
theorem traceCap_at_scale (H : AnchorCodeEstimate) {n b₀ : ℕ} {R w : ℝ}
    (hn : 1≤n) (hR : 1<R) (hw : 0<w) (hb : 1≤b₀)
    (h : ℕ) (G : ZMat n n) (htr : ((Matrix.trace G:ℤ):ℝ) ≤ (n:ℝ)^2) :
    let S := n/b₀+Nat.floor ((n:ℝ)*Real.log R/w)
    (realizationCount n n G : ℝ) ≤
      ((S:ℝ)+1)*((n:ℝ)*((2*h+1:ℕ):ℝ)^n)^S *
      ((sparseTablePlaceChoices n:ℕ):ℝ)^(n^2/(h+1)^2) * anchorCodeFactor n b₀ R w := by
  classical
  let S := n/b₀+Nat.floor ((n:ℝ)*Real.log R/w)
  obtain ⟨f,hlit,hest⟩ := H (n := n) hR hw hb
  have cover (X : ZMat n n) (hx : X ∈ realizations n n G) : natNormSq X ≤ n^2 ∧ rowGram X = G ∧
      ∃ k : AnchorCodeTraceCap n S h, f X = unpack k := by
    have hz : rowGram X = G := hx
    have hi : Matrix.trace G ≤ (n:ℤ)^2 := by exact_mod_cast htr
    rw [← hz,← natNormSq_cast] at hi
    have he : natNormSq X ≤ n^2 := by exact_mod_cast hi
    exact ⟨he,hz,pack_exists X he (f X) (hlit X)⟩
  have hh := anchor_family_bound f unpack (realizations n n G)
    (anchorCodeFactor n b₀ R w) cover (hest G)
  have hcard := anchorCodeInFull_card (α := Letter h) (S := S) hn (by simp [Letter])
  simp only [Fintype.card_fin] at hcard
  have keycard : Fintype.card (AnchorCodeTraceCap n S h) ≤
      (S+1)*(n*(2*h+1)^n)^S*(sparseTablePlaceChoices n)^(n^2/(h+1)^2) := by
    rw [Fintype.card_prod,sparseTable_card,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hcard
  have hcast : (Fintype.card (AnchorCodeTraceCap n S h) : ℝ) ≤
      ((S:ℝ)+1)*((n:ℝ)*((2*h+1:ℕ):ℝ)^n)^S*((sparseTablePlaceChoices n:ℕ):ℝ)^(n^2/(h+1)^2) := by
    exact_mod_cast keycard
  exact hh.trans (mul_le_mul_of_nonneg_right hcast
    (CodeCountArithmetic.anchorProjectionFactor_nonneg n b₀ R w n))

end HadamardCount.SingleScale
