module

import BHC5CurveRowsPhysical

public import BHRowChartStatement

import BHRowChartRows
import BHRowChartDescent
import BHLinearDephase

/-! Reading the diagonal outer blocks recovers the independent seed solutions.
This identifies the intersection inside the full space of phase velocities. -/

public section

noncomputable section

namespace BHRowChart

open BHT11Amplify Module
open BHPrintedPair.P8 (base atFirst)
open BHP3Rect.Numbered (rows)
open Butson.LinearDephase (anchored)
open Butson.SheetMeasure.CurveRows (rows_eq)

variable {I : Type} [Fintype I] [Nonempty I] {K : Matrix I I ℂ}

/-- One rational solution in the original, dephased seed coordinates. -/
private def localRows : Submodule ℚ (Matrix (Fin 6) (Fin 6) ℚ) :=
  rows (Rat.castHom ℂ) base ⊓ anchored ℚ 0

private theorem local_rank (h : seedCount) : finrank ℚ localRows = 1 := by
  have e : atFirst (Rat.castHom ℂ) base 0 = (localRows : Set _) := rfl
  rwa [seedCount, e, Submodule.span_eq] at h

/-- The diagonal block in a slice array contains all entries of that outer row. -/
private def diagonal (X : Array I ℚ) (i : I) : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun a b => X (i, a) (i, b)

omit [Fintype I] [Nonempty I] in
private theorem recover (X : Array I ℚ) (h : X ∈ slice I ℚ) :
    copyRows (diagonal X) = X := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  exact h.1 i a i j b

/-- Independent copies and reading the diagonal blocks are inverse linear maps. -/
private def splitSlice (hK : hadamard K) :
    (I → localRows) ≃ₗ[ℚ] ↥(slice I ℚ ⊓ rows (Rat.castHom ℂ) (product K base)) where
  toFun X := ⟨copyRows (fun i => (X i).val),
    ⟨fun _ _ _ _ _ => rfl, fun i a _ => (X i).property.2.1 a,
      fun i _ b => (X i).property.2.2 b⟩,
    (copy_tangent _ hK _).mpr (fun i => (X i).property.1)⟩
  invFun Y i := ⟨diagonal Y.val i, by
    have h := (copy_tangent (Rat.castHom ℂ) hK (diagonal Y.val)).mp
      (by rw [recover _ Y.property.1]; exact Y.property.2)
    exact ⟨h i, fun a => Y.property.1.2.1 i a i,
      fun b => Y.property.1.2.2 i i b⟩⟩
  left_inv _ := rfl
  right_inv Y := Subtype.ext (recover _ Y.property.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The slice has exactly one rational phase parameter per outer row. -/
theorem rational_slice_rank (hK : hadamard K) (count : seedCount) :
    finrank ℚ ↥(slice I ℚ ⊓ rationalRows K) = Fintype.card I := by
  rw [rationalRows, rows_eq, ← (splitSlice hK).finrank_eq, finrank_pi_fintype]
  simp [local_rank count]

/-- No further directions of the rational span enter the slice. -/
theorem intersection (hK : hadamard K) (count : seedCount) : Intersection K := by
  obtain ⟨h, r⟩ := slice_extension (rationalRows K)
  exact ⟨h, r.trans (rational_slice_rank hK count)⟩

end BHRowChart

end
