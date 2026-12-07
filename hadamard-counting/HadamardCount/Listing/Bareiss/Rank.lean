/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.FromRows
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The number of pivot rows is the rank

`PivotBasis.rankGram`: when the pivot rows form a basis of the row span of `A`, their number
is the rank of `A Aᵀ` over `ℝ`.
-/

public section

noncomputable section
namespace HadamardCount.Listing.Bareiss
variable {m n : ℕ}

theorem PivotBasis.rankGram {A : ZMat m n} {rows : Array (Fin m)} (h : PivotBasis A rows) :
    ((Int.castRingHom ℝ).mapMatrix (rowGram A)).rank = rows.size := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ _
  let D : Matrix (Fin m) (Fin n) ℝ := fun i j => (A i j:ℝ)
  have he : D.row = e ∘ realRow A := rfl
  have hgt : (Int.castRingHom ℝ).mapMatrix (rowGram A) = D * D.transpose := by
    ext i j
    change ((rowGram A i j:ℤ):ℝ) = ∑ k, (A i k:ℝ)*(A j k:ℝ)
    simp [rowGram,Matrix.mul_apply,Matrix.transpose_apply]
  have span_eq : Submodule.span ℝ (Set.range (realRow A)) =
      Submodule.span ℝ (Set.range (realRow A ∘ pivotRow rows)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
      exact h.2.2.2.2 i
    · apply Submodule.span_mono; rintro _ ⟨i,rfl⟩
      exact ⟨_,rfl⟩
  rw [hgt,Matrix.rank_self_mul_transpose,Matrix.rank_eq_finrank_span_row,he]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (e.toLinearMap ∘ realRow A))) = _
  rw [Set.range_comp,←Submodule.map_span,LinearEquiv.finrank_map_eq,span_eq,
    finrank_span_eq_card h.2.2.2.1,Fintype.card_fin]

end HadamardCount.Listing.Bareiss
