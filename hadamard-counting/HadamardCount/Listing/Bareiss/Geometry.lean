/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import HadamardCount.Listing.Bareiss.Minors
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Pivots of a Gram matrix and the row span

For the Gram matrix `G = A Aᵀ` of an integer matrix `A`, every principal minor is
nonnegative (`principal_nonnegative`) and is nonzero exactly when the rows it selects are
linearly independent over `ℝ` (`principal_ne_iff`). When `G[I,I]` is nonsingular, the pivot
`singleMinor G I k k` is positive exactly when row `k` lies outside the span of the rows `I`
(`positive_pivot_iff`), and zero otherwise; a positive pivot forces `I` to have fewer than
`n` rows (`positive_pivot_fits_rank`).
-/

public section


noncomputable section
namespace HadamardCount.Listing.Bareiss
open Matrix
open scoped BigOperators InnerProductSpace
variable {s : Type*} [Fintype s] [DecidableEq s] {m n : ℕ}

/-- Row `i` of an integer matrix `A`, viewed as a vector in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def realRow (A : ZMat m n) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => (A i j : ℝ)

theorem real_gram (A : ZMat m n) (I : s → Fin m) :
    (Int.castRingHom ℝ).mapMatrix ((rowGram A).submatrix I I) = Matrix.gram ℝ (realRow A ∘ I) :=
      by
  apply Matrix.ext
  intro i j
  simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.submatrix_apply,Matrix.gram_apply,
    Function.comp_apply,realRow,PiLp.inner_apply,rowGram,
    Matrix.mul_apply,Matrix.transpose_apply,mul_comm]

theorem principal_cast (A : ZMat m n) (I : s → Fin m) :
    ((((rowGram A).submatrix I I).det:ℤ):ℝ) = (Matrix.gram ℝ (realRow A ∘ I)).det := by
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_det,real_gram]

theorem principal_nonnegative (A : ZMat m n) (I : s → Fin m) :
    0 ≤ ((rowGram A).submatrix I I).det := by
  have h := (Matrix.posSemidef_gram ℝ (realRow A ∘ I)).det_nonneg
  rw [←principal_cast] at h
  exact_mod_cast h

theorem principal_ne_iff (A : ZMat m n) (I : s → Fin m) :
    ((rowGram A).submatrix I I).det ≠ 0 ↔ LinearIndependent ℝ (realRow A ∘ I) := by
  rw [←Matrix.det_gram_ne_zero_iff_linearIndependent,←principal_cast]
  exact_mod_cast Iff.rfl

private def optionIndices (s : Type*) : Option s ≃ s ⊕ Fin 1 where
  toFun := fun o => o.elim (Sum.inr 0) Sum.inl
  invFun := Sum.elim some (fun _ => none)
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | inl i => rfl
    | inr i => have h : i=0 := Subsingleton.elim _ _; subst i; rfl

omit [Fintype s] [DecidableEq s] in
theorem independent_append (A : ZMat m n) (I : s → Fin m) (k : Fin m) :
    LinearIndependent ℝ (realRow A ∘ append I k) ↔
      LinearIndependent ℝ (realRow A ∘ I) ∧
        realRow A k ∉ Submodule.span ℝ (Set.range (realRow A ∘ I)) := by
  rw [← linearIndependent_equiv (optionIndices s),linearIndependent_option]
  rfl

theorem positive_pivot_iff (A : ZMat m n) (I : s → Fin m) (k : Fin m)
    (hI : ((rowGram A).submatrix I I).det ≠ 0) :
    0 < singleMinor (rowGram A) I k k ↔
      realRow A k ∉ Submodule.span ℝ (Set.range (realRow A ∘ I)) := by
  change 0<((rowGram A).submatrix (append I k) (append I k)).det ↔ _
  rw [lt_iff_le_and_ne, and_iff_right (principal_nonnegative A (append I k)),ne_comm,
    principal_ne_iff,independent_append,and_iff_right ((principal_ne_iff A I).mp hI)]

theorem positive_pivot_fits_rank (A : ZMat m n) (I : s → Fin m) (k : Fin m)
    (hk : 0 < singleMinor (rowGram A) I k k) : Fintype.card s < n := by
  have hi := (principal_ne_iff A (append I k)).mp (ne_of_gt hk)
  have hb := hi.fintype_card_le_finrank
  simpa [finrank_euclideanSpace_fin] using hb

end HadamardCount.Listing.Bareiss
