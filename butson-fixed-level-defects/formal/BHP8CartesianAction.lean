module

public import BHP8PeakAngles

public import BHP8SyncModel
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.BigOperators.Fin

public section

/- Ordered right-column action. Input and output are always in
   Cartesian coordinates; this file does not identify an oblique frame. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Cartesian

/-- Real three-by-three matrices in Cartesian coordinates. -/
abbrev Board := Matrix (Fin 3) (Fin 3) ℝ
export Butson.EightMoment.PeakBridge (SO3)

/-- Select the corresponding standard basis vector of three-space. -/
@[expose] def axis (i : Fin 3) : Point := if i=0 then e else if i=1 then f else j
/-- Read one of the three coordinates of a point. -/
@[expose] def coord (x : Point) (i : Fin 3) : ℝ := if i=0 then x.1 else if i=1 then x.2.1 else x.2.2

/-- Dot one matrix row with the coordinates of the point. -/
@[expose] def atRow (M : Board) (x : Point) (i : Fin 3) : ℝ :=
  M i 0*x.1 + M i 1*x.2.1 + M i 2*x.2.2

/-- Apply the three matrix rows to a Cartesian point. -/
@[expose] def op (M : Board) (x : Point) : Point := (atRow M x 0,atRow M x 1,atRow M x 2)
/-- Interpret a special orthogonal matrix as a motion of Cartesian points. -/
@[expose] def toCartesian (M : SO3) : Sync.Move := op M.val

theorem three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

theorem step (M N : Board) (x : Point) (i : Fin 3) :
    atRow (M*N) x i = atRow M (op N x) i := by
  simp only [atRow,op,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem op_mul (M N : Board) : op (M*N) = op M ∘ op N := by
  funext x
  exact Prod.ext (step M N x 0) (Prod.ext (step M N x 1) (step M N x 2))

theorem op_one : op (1 : Board) = id := by
  funext x
  simp [op,atRow,show (0 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 0 by decide,show (0 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

theorem toCartesian_mul (M N : SO3) : toCartesian (M*N) = toCartesian M ∘ toCartesian N :=
  op_mul M.val N.val

theorem toCartesian_one : toCartesian 1 = id := op_one

theorem probe (M : Board) (i k : Fin 3) : coord (op M (axis k)) i = M i k := by
  have at_i (x : Point) : coord (op M x) i = atRow M x i := by
    rcases three_cases i with rfl | rfl | rfl <;> rfl
  rw [at_i]
  rcases three_cases k with rfl | rfl | rfl
  · change M i 0*1+M i 1*0+M i 2*0 = _
    ring
  · change M i 0*0+M i 1*1+M i 2*0 = _
    ring
  · change M i 0*0+M i 1*0+M i 2*1 = _
    ring

theorem injective : Function.Injective toCartesian := by
  intro M N h
  apply Subtype.ext
  apply Matrix.ext
  intro i k
  rw [← probe M.val i k,← probe N.val i k]
  exact congrArg (fun x : Point => coord x i) (congrFun h (axis k))

theorem continuous_entry (i k : Fin 3) : Continuous (fun M : SO3 => M.val i k) :=
  (show Continuous (fun M : SO3 => M.val) from continuous_subtypeVal).matrix_elem i k

theorem continuous : Continuous toCartesian := by
  apply continuous_pi
  intro x
  have part (i : Fin 3) : Continuous (fun M : SO3 => atRow M.val x i) := by
    unfold atRow
    exact (((continuous_entry i 0).mul continuous_const).add
      ((continuous_entry i 1).mul continuous_const)).add
        ((continuous_entry i 2).mul continuous_const)
  exact (part 0).prodMk ((part 1).prodMk (part 2))

end Butson.EightMoment.Rotation.Circles.Cartesian
