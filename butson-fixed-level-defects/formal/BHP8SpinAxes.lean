module

public import BHP8CartesianAction

public import BHP8PeakAngles
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

public section

/- Real rotations only. The determinant test excludes the other
   component of O(3), whose principal minors have the opposite sign. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Spin

open scoped Matrix
open Butson.EightMoment.Rotation.Circles.Cartesian renaming Board → M3

/-- One plus the rotation trace, equal to four times the squared half-angle cosine. -/
@[expose] def X (g : SO3) : ℝ := 1 + g.val.trace
/-- Skew part of a pair of matrix entries without the factor of one half. -/
@[expose] def Y (i j : Fin 3) (g : SO3) : ℝ := g.val i j - g.val j i
/-- Trace of the two diagonal entries in the chosen coordinate plane. -/
@[expose] def Z (i j : Fin 3) (g : SO3) : ℝ := g.val i i + g.val j j

theorem X_cont : Continuous X := by
  have c : Continuous (fun g : SO3 => g.val) := continuous_subtypeVal
  exact continuous_const.add c.matrix_trace

theorem Y_cont (i j : Fin 3) : Continuous (Y i j) := by
  have c : Continuous (fun g : SO3 => g.val) := continuous_subtypeVal
  exact (c.matrix_elem i j).sub (c.matrix_elem j i)

theorem Z_cont (i j : Fin 3) : Continuous (Z i j) := by
  have c : Continuous (fun g : SO3 => g.val) := continuous_subtypeVal
  exact (c.matrix_elem i i).add (c.matrix_elem j j)

theorem axes (g : SO3) :
    g.val * g.valᵀ = 1 ∧ g.val.adjugate = g.valᵀ := by
  obtain ⟨ho,hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.property
  have p := (Matrix.mem_orthogonalGroup_iff _ _).mp ho
  have a : g.val.adjugate * g.val = 1 := by
    rw [Matrix.adjugate_mul, hd, one_smul]
  refine ⟨p, ?_⟩
  calc
    _ = g.val.adjugate * (g.val * g.valᵀ) := by rw [p, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, a, Matrix.one_mul]

theorem sum_diag (g : SO3) : Z 0 1 g + Z 0 2 g + Z 1 2 g = 2 * (X g - 1) := by
  change _ = 2 * (1 + (∑ i : Fin 3, g.val i i) - 1)
  rw [Fin.sum_univ_three]
  unfold Z
  ring

theorem sum_skew (g : SO3) :
    Y 0 1 g ^ 2 + Y 0 2 g ^ 2 + Y 1 2 g ^ 2 = (4-X g) * X g := by
  have r (i : Fin 3) : (g.val * g.valᵀ) i i = 1 := by
    rw [(axes g).1]; simp
  have a (i : Fin 3) : g.val.adjugate i i = g.val i i := by
    rw [(axes g).2, Matrix.transpose_apply]
  have r₀ := r 0
  have r₁ := r 1
  have r₂ := r 2
  have a₀ := a 0
  have a₁ := a 1
  have a₂ := a 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] at r₀ r₁ r₂
  simp [Matrix.adjugate_fin_three] at a₀ a₁ a₂
  have tx : X g = 1 + (g.val 0 0 + g.val 1 1 + g.val 2 2) := by
    change 1 + (∑ i : Fin 3, g.val i i) = _
    rw [Fin.sum_univ_three]
  rw [tx]
  unfold Y
  ring_nf at r₀ r₁ r₂ a₀ a₁ a₂ ⊢
  linarith only [r₀, r₁, r₂, a₀, a₁, a₂]

end Butson.EightMoment.PeakBridge.Spin
end
