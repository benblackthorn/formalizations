module

public import BHP3GridProbe

import Mathlib.LinearAlgebra.Matrix.ToLin

public section

/- Coordinate equations for an arbitrary operator built by stitch.
This is NOT yet a theorem about all commuting endomorphisms. -/
namespace BHP3Rect.Paired
open Gauss Spectrum.Listed BHP3Minor.Lift

variable (χ : Phase ℂ) (b : ℂ) (v : F)

theorem letter_solo (x : Vec) (i : Solo) :
    letter χ b v x (.inl i) = soloVal χ v i * x (.inl i) := rfl

theorem letter_col (x : Vec) (i : Wave) :
    colAt (letter χ b v x) i = (tripleMat χ b v i).mulVec (colAt x i) := rfl

private theorem distribute (M : Raw ℂ) (f : Wave → Fin 3 → ℂ) :
    M.mulVec (∑ j : Wave, f j) = ∑ j : Wave, M.mulVec (f j) := by
  change Matrix.toLin' M (∑ j : Wave, f j) = ∑ j : Wave, Matrix.toLin' M (f j)
  rw [map_sum]

variable (d : StripeArray) (H : LaneArray)

theorem left_action :
    (letter χ b v).comp (stitch d H) =
      stitch (fun i j => soloVal χ v i * d i j)
        (fun i j => tripleMat χ b v i * H i j) := by
  apply LinearMap.ext
  intro x
  change letter χ b v (stitch d H x) = _
  apply same_cells
  · intro i
    rw [letter_solo, stitch_solo, stitch_solo, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
  · intro i
    rw [letter_col, stitch_col, stitch_col, distribute]
    simp only [Matrix.mulVec_mulVec]

theorem right_action :
    (stitch d H).comp (letter χ b v) =
      stitch (fun i j => d i j * soloVal χ v j)
        (fun i j => H i j * tripleMat χ b v j) := by
  apply LinearMap.ext
  intro x
  change stitch d H (letter χ b v x) = _
  apply same_cells
  · intro i
    simp only [stitch_solo, letter_solo, mul_assoc]
  · intro i
    simp only [stitch_col, letter_col, Matrix.mulVec_mulVec]

theorem cross_iff :
    stitch d H ∈ endSpace (letter χ b v) ↔
      (∀ i j, soloVal χ v i * d i j = d i j * soloVal χ v j) ∧
      ∀ i j, tripleMat χ b v i * H i j = H i j * tripleMat χ b v j := by
  have h : stitch d H ∈ endSpace (letter χ b v) ↔
      (letter χ b v).comp (stitch d H) = (stitch d H).comp (letter χ b v) := by
    rw [end_iff]
    exact ⟨fun e => LinearMap.ext e,fun e x => congrArg (fun T : Vec →ₗ[ℂ] Vec => T x) e⟩
  rw [h, left_action, right_action, stitch_eq]

end BHP3Rect.Paired
