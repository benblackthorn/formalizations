module

public import BHP8CartesianAction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin

public section

/- Equality of the Cartesian target and the specified real matrix group.
   Neither linearity of a point-map nor surjectivity of the chart is assumed. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Cartesian

/-- Real matrix having the three prescribed vectors as columns. -/
def columns (x y z : Point) : Board :=
  Matrix.of fun i k => if k=0 then coord x i else if k=1 then coord y i else coord z i

theorem det_cols (x y z : Point) : (columns x y z).det = volume x y z := by
  rw [Matrix.det_fin_three]
  simp [columns,coord,volume,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem action_columns (M : Board) (x y z : Point) :
    M * columns x y z = columns (op M x) (op M y) (op M z) := by
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases k with rfl | rfl | rfl <;> rfl

theorem adjoint (M : Board) (x y : Point) :
    dot (op M x) y = dot x (op M.transpose y) := by
  simp only [dot,op,atRow,Matrix.transpose_apply]
  ring

theorem proper (M : SO3) : ProperMove (toCartesian M) := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.mp M.property
  have m := (Matrix.mem_orthogonalGroup_iff' _ _).mp h.1
  change ProperMove (op M.val)
  constructor
  · intro x y
    rw [adjoint]
    change dot x ((op M.val.transpose ∘ op M.val) y) = _
    rw [← op_mul,m,op_one]; rfl
  · intro x y z
    rw [← det_cols,← action_columns,Matrix.det_mul,h.2,one_mul,det_cols]

/-- Reconstruct the matrix of a Cartesian motion from the images of the coordinate axes. -/
def original (G : Sync.Move) : Board := columns (G e) (G f) (G j)

theorem col_at (G : Sync.Move) (i k : Fin 3) :
    original G i k = coord (G (axis k)) i := by
  rcases three_cases k with rfl | rfl | rfl <;> rfl

theorem orth {G : Sync.Move} (p : ProperMove G) :
    original G ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
  simp only [Matrix.transpose_apply,col_at]
  change dot (G (axis i)) (G (axis k)) = if i=k then 1 else 0
  rw [p.metric]
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases k with rfl | rfl | rfl <;>
    norm_num [axis,dot,e,f,j,show (0 : Fin 3) ≠ 1 by decide,
      show (1 : Fin 3) ≠ 0 by decide,show (0 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 1 by decide]

theorem realize {G : Sync.Move} (p : ProperMove G) : ∃ M : SO3, toCartesian M = G := by
  have h := orth p
  have d : (original G).det = 1 := by
    unfold original
    rw [det_cols,p.orientation]
    norm_num [volume,e,f,j]
  refine ⟨⟨original G,Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨h,d⟩⟩,?_⟩
  funext x
  have v : op (original G).transpose (G x) = x := by
    change (dot (G e) (G x),dot (G f) (G x),dot (G j) (G x)) = x
    rw [p.metric,p.metric,p.metric]
    simp [dot,e,f,j]
  change op (original G) x = G x
  calc
    _ = op (original G) (op (original G).transpose (G x)) :=
      congrArg (op (original G)) v.symm
    _ = G x := by
      change (op (original G) ∘ op (original G).transpose) (G x) = G x
      rw [← op_mul,(Matrix.mem_orthogonalGroup_iff _ _).mp h,op_one]; rfl

end Butson.EightMoment.Rotation.Circles.Cartesian
