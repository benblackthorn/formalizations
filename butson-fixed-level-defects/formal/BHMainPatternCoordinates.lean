module

public import BHMainPatternFibres

import Mathlib.LinearAlgebra.Dimension.Free

public section

noncomputable section

namespace BHMain.Pattern
open scoped BigOperators

variable {I : Type} [Fintype I]

/-- Extend rational phase velocities entrywise to real scalars. -/
@[expose] def liftQ (Y : Matrix I I ℚ) : Matrix I I ℝ :=
  Matrix.of fun i j => algebraMap ℚ ℝ (Y i j)

/-- Real span of the rational solutions to the row equations. -/
@[expose] def hull (H : Matrix I I ℂ) : Submodule ℝ (Matrix I I ℝ) :=
  Submodule.span ℝ (Set.range fun Y : ↥(rationalRows H) => liftQ Y.val)

theorem in_hull {H : Matrix I I ℂ} {X : Matrix I I ℝ} (h : Cancels H X) :
    X ∈ hull H := by
  classical
  let entries : I × I → ℝ := fun ij => X ij.1 ij.2
  let L := Submodule.span ℚ (Set.range entries)
  let : Module.Finite ℚ L :=
    Module.Finite.span_of_finite ℚ (Set.finite_range entries)
  let v (i j : I) : ↥L :=
    ⟨X i j, Submodule.subset_span (show X i j ∈ Set.range entries from ⟨(i,j), rfl⟩)⟩
  let B := Module.finBasis ℚ ↥L
  let Y (r : Fin (Module.finrank ℚ ↥L)) : Matrix I I ℚ :=
    Matrix.of fun i j => B.repr (v i j) r
  have good (r) : Y r ∈ rationalRows H := by
    apply rational_member h
    intro i t j l e
    have g : v i j - v t j = v i l - v t l := Subtype.ext e
    have d := congrArg (fun w : ↥L => B.repr w r) g
    change B.repr (v i j) r - B.repr (v t j) r =
      B.repr (v i l) r - B.repr (v t l) r
    simpa only [map_sub, sub_apply] using d
  have recover : X = ∑ r, (B r).val • liftQ (Y r) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    calc
      X i j = L.subtype (v i j) := rfl
      _ = L.subtype (∑ r, B.repr (v i j) r • B r) :=
        congrArg L.subtype (B.sum_repr (v i j)).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_smul, Algebra.smul_def, Matrix.smul_apply, smul_eq_mul]
        change algebraMap ℚ ℝ (B.repr (v i j) r) * (B r).val =
          (B r).val * algebraMap ℚ ℝ (B.repr (v i j) r)
        exact mul_comm _ _
  rw [recover]
  unfold hull
  apply Submodule.sum_mem
  intro r _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨Y r, good r⟩, rfl⟩

end BHMain.Pattern
