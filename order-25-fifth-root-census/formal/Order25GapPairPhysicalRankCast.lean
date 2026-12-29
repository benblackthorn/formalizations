module

public import Order25GapPairPhysicalCoefficientMatrix
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Analysis.Complex.Basic

/-! Prove rank preservation for the rectangular coefficient matrix under extension of scalars.
-/

public section

namespace LegendrePairs.Order25.FifthCensus.GapPair

open Matrix
open scoped Matrix ComplexOrder

private theorem square_rank_cast {I : Type} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℚ) :
    (G.map (Rat.castHom ℂ)).rank = G.rank := by
  classical
  let f : ℚ →+* ℂ := Rat.castHom ℂ
  obtain ⟨V,U,e,hV,hU,hform⟩ := Matrix.exists_rank_normal_form G
  let d : Fin G.rank ⊕ Fin (Fintype.card I - G.rank) → ℚ :=
    Sum.elim (fun _ => 1) (fun _ => 0)
  have hD :
      Matrix.fromBlocks (1 : Matrix (Fin G.rank) (Fin G.rank) ℚ) 0 0 0 =
        Matrix.diagonal d := by
    simpa only [d, Matrix.diagonal_one, Matrix.diagonal_zero] using
      (Matrix.fromBlocks_diagonal (fun _ : Fin G.rank => (1 : ℚ))
        (fun _ : Fin (Fintype.card I - G.rank) => (0 : ℚ)))
  rw [hD] at hform
  have unit_cast (N : Matrix I I ℚ) (hN : IsUnit N) :
      IsUnit (N.map f).det := by
    change IsUnit (f.mapMatrix N).det
    rw [← f.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det N).mp hN).map f
  have mapped_form :
      V.map f * G.map f * U.map f =
        (Matrix.diagonal (fun i => f (d i))).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hform]
    ext i j
    change f (Matrix.diagonal d (e i) (e j)) =
      Matrix.diagonal (fun k => f (d k)) (e i) (e j)
    by_cases h : e i = e j
    · rw [h, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
  have diag_rank :
      (Matrix.diagonal (fun i => f (d i))).rank = (Matrix.diagonal d).rank := by
    rw [Matrix.rank_diagonal, Matrix.rank_diagonal]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    constructor
    · intro h hd
      exact h (by rw [hd, map_zero])
    · intro h hd
      exact h (f.injective (hd.trans (map_zero f).symm))
  have Gd : G.rank = (Matrix.diagonal d).rank := by
    calc
      G.rank = (V * G * U).rank := by
        rw [Matrix.rank_mul_eq_left_of_isUnit_det U (V * G)
          ((Matrix.isUnit_iff_isUnit_det U).mp hU),
          Matrix.rank_mul_eq_right_of_isUnit_det V G
            ((Matrix.isUnit_iff_isUnit_det V).mp hV)]
      _ = (Matrix.diagonal d).rank := by rw [hform, Matrix.rank_submatrix]
  change (G.map f).rank = G.rank
  calc
    (G.map f).rank = (V.map f * G.map f * U.map f).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (unit_cast U hU),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (unit_cast V hV)]
    _ = (Matrix.diagonal (fun i => f (d i))).rank := by
      rw [mapped_form, Matrix.rank_submatrix]
    _ = (Matrix.diagonal d).rank := diag_rank
    _ = G.rank := Gd.symm

/-- Rank preservation for the exact rectangular physical coefficient matrix.
Square normal form is used on its Gram matrix, not the Berezin operator. -/
theorem physicalCoeffMatrix_rank_cast (A : GapData.EMatrix) :
    (physicalCoeffMatrix ℚ A).rank = (physicalCoeffMatrix ℂ A).rank := by
  classical
  let M := physicalCoeffMatrix ℚ A
  let f : ℚ →+* ℂ := Rat.castHom ℂ
  have cast_adj : (Mᵀ).map f = (M.map f)ᴴ := by
    ext i j
    change (M j i : ℂ) = starRingEnd ℂ (M j i : ℂ)
    exact (map_ratCast (starRingEnd ℂ) (M j i)).symm
  have cast_gram : (Mᵀ * M).map f = (M.map f)ᴴ * M.map f := by
    rw [Matrix.map_mul, cast_adj]
  calc
    (physicalCoeffMatrix ℚ A).rank = (Mᵀ * M).rank :=
      (Matrix.rank_transpose_mul_self M).symm
    _ = ((Mᵀ * M).map f).rank := (square_rank_cast (Mᵀ * M)).symm
    _ = ((M.map f)ᴴ * M.map f).rank := by rw [cast_gram]
    _ = (M.map f).rank := Matrix.rank_conjTranspose_mul_self _
    _ = (physicalCoeffMatrix ℂ A).rank := by rw [physicalCoeffMatrix_map]

theorem physicalCoeffMatrix_nullity (A : GapData.EMatrix) :
    Module.finrank ℚ ↥((physicalCoeffMatrix ℚ A).mulVecLin.ker) =
      Module.finrank ℂ ↥((physicalCoeffMatrix ℂ A).mulVecLin.ker) :=
  physicalCoeffMatrix_nullity_of_rank A (physicalCoeffMatrix_rank_cast A)

end LegendrePairs.Order25.FifthCensus.GapPair
