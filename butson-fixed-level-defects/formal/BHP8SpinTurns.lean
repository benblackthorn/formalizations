module

public import BHP8SpinAxes
public import BHP8SpinDifference

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

public section

/- The plane (i,j) has block [c,-s;s,c]. Right multiplication, not
   left multiplication, gives the stated sign of the skew coordinate. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Spin
open Butson.EightMoment.Rotation.Circles.Cartesian renaming Board → M3

open scoped Matrix

/-- Cosine of the plane rotation with half-angle tangent `t`. -/
@[expose] def co (t : ℝ) : ℝ := 1 - t * step t

theorem co_step (t : ℝ) : co t ^ 2 + step t ^ 2 = 1 := by
  have h : 1+t^2 ≠ 0 := by positivity
  unfold co step
  field_simp [h]; ring

open Butson.EightMoment.Rotation.Circles.Cartesian renaming three_cases → cases3

/-- Matrix rotating the first two Cartesian coordinates and fixing the third. -/
def P01 (t : ℝ) : M3 :=
  !![co t, -step t, 0;
     step t, co t, 0;
     0, 0, 1]

/-- Special orthogonal rotation in the plane of the first two axes. -/
def R01 (t : ℝ) : SO3 := by
  refine ⟨P01 t, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩⟩
  · apply Matrix.ext
    intro i j
    rcases cases3 i with rfl | rfl | rfl <;>
      rcases cases3 j with rfl | rfl | rfl <;>
      simp [P01, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith only [co_step t]
  · simp [P01, Matrix.det_fin_three]; nlinarith only [co_step t]

theorem move01 (g : SO3) (t : ℝ) :
    X (g * R01 t) = nextX t (X g) (Y 0 1 g) (Z 0 1 g) ∧
    Y 0 1 (g * R01 t) = nextY t (Y 0 1 g) (Z 0 1 g) := by
  have e : (g * R01 t).val = g.val * P01 t := rfl
  have a (x : SO3) : X x = 1 + (∑ i : Fin 3, x.val i i) := rfl
  constructor <;>
    simp only [a, Y, Z, e] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, P01, nextX, nextY, co] <;> ring

/-- Matrix rotating the first and third Cartesian coordinates and fixing the second. -/
def P02 (t : ℝ) : M3 :=
  !![co t, 0, -step t;
     0, 1, 0;
     step t, 0, co t]

/-- Special orthogonal rotation in the plane of the first and third axes. -/
def R02 (t : ℝ) : SO3 := by
  refine ⟨P02 t, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩⟩
  · apply Matrix.ext
    intro i j
    rcases cases3 i with rfl | rfl | rfl <;>
      rcases cases3 j with rfl | rfl | rfl <;>
      simp [P02, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith only [co_step t]
  · simp [P02, Matrix.det_fin_three]; nlinarith only [co_step t]

theorem move02 (g : SO3) (t : ℝ) :
    X (g * R02 t) = nextX t (X g) (Y 0 2 g) (Z 0 2 g) ∧
    Y 0 2 (g * R02 t) = nextY t (Y 0 2 g) (Z 0 2 g) := by
  have e : (g * R02 t).val = g.val * P02 t := rfl
  have a (x : SO3) : X x = 1 + (∑ i : Fin 3, x.val i i) := rfl
  constructor <;>
    simp only [a, Y, Z, e] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, P02, nextX, nextY, co] <;> ring

/-- Matrix rotating the second and third Cartesian coordinates and fixing the first. -/
def P12 (t : ℝ) : M3 :=
  !![1, 0, 0;
     0, co t, -step t;
     0, step t, co t]

/-- Special orthogonal rotation in the plane of the last two axes. -/
def R12 (t : ℝ) : SO3 := by
  refine ⟨P12 t, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩⟩
  · apply Matrix.ext
    intro i j
    rcases cases3 i with rfl | rfl | rfl <;>
      rcases cases3 j with rfl | rfl | rfl <;>
      simp [P12, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith only [co_step t]
  · simp [P12, Matrix.det_fin_three]; nlinarith only [co_step t]

theorem move12 (g : SO3) (t : ℝ) :
    X (g * R12 t) = nextX t (X g) (Y 1 2 g) (Z 1 2 g) ∧
    Y 1 2 (g * R12 t) = nextY t (Y 1 2 g) (Z 1 2 g) := by
  have e : (g * R12 t).val = g.val * P12 t := rfl
  have a (x : SO3) : X x = 1 + (∑ i : Fin 3, x.val i i) := rfl
  constructor <;>
    simp only [a, Y, Z, e] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, P12, nextX, nextY, co] <;> ring

end Butson.EightMoment.PeakBridge.Spin
end
