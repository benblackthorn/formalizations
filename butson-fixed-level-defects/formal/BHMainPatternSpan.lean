module

public import BHMainPatternCoordinates

import Mathlib.LinearAlgebra.Dimension.Free

public section

noncomputable section

namespace BHMain.Pattern
open BHT11Amplify
open scoped BigOperators

variable {I : Type} [Fintype I]

theorem finite_bound {n : ℕ} (f : Fin n → Matrix I I ℝ) :
    Module.finrank ℝ ↥(Submodule.span ℝ (Set.range f)) ≤ n := by
  classical
  have sub : (Set.range f).toFinset ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨r,rfl⟩ := (Set.mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  calc
    _ ≤ (Set.range f).toFinset.card := by apply finrank_span_le_card
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

theorem hull_bound (H : Matrix I I ℂ) : Module.finrank ℝ ↥(hull H) ≤ rational H := by
  classical
  let S := rationalRows H
  let B := Module.finBasis ℚ ↥S
  let f : Fin (Module.finrank ℚ ↥S) → Matrix I I ℝ := fun r => liftQ (B r).val
  have contain : hull H ≤ Submodule.span ℝ (Set.range f) := by
    unfold hull
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,rfl⟩
    have expandY : Y.val = ∑ r, B.repr Y r • (B r).val := by
      calc
        _ = S.subtype (∑ r, B.repr Y r • B r) :=
          congrArg S.subtype (B.sum_repr Y).symm
        _ = _ := by simp only [map_sum, map_smul]; rfl
    have recover : liftQ Y.val =
        ∑ r, algebraMap ℚ ℝ (B.repr Y r) • f r := by
      apply Matrix.ext
      intro i j
      change algebraMap ℚ ℝ (Y.val i j) = _
      have cell : Y.val i j = (∑ r, B.repr Y r • (B r).val) i j :=
        congrArg (fun M : Matrix I I ℚ => M i j) expandY
      rw [cell, Matrix.sum_apply, map_sum, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, f, liftQ, Matrix.of_apply]
    dsimp only
    rw [recover]
    apply Submodule.sum_mem
    intro r _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨r,rfl⟩
  unfold rational
  rw [Exceptional.full_space]
  exact (Submodule.finrank_mono contain).trans (finite_bound f)

end BHMain.Pattern
