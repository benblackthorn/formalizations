module

public import BHT1DiagonalRanks
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul

import Mathlib.LinearAlgebra.Matrix.Kronecker

public section

/- The exact diagonal tensor action is special unitary. The determinant
   of the original matrix need not have finite order. -/
namespace Butson.TensorScale.Local

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

theorem paired_unit (A : G →* Matrix ι ι ℂ) (x : G)
    (hu : A x ∈ unitary (Matrix ι ι ℂ)) :
    pairAction A x * (pairAction A x).conjTranspose = 1 ∧
    (pairAction A x).det = 1 := by
  have h : A x * (A x).conjTranspose = 1 := (Unitary.mem_iff.mp hu).2
  have t : ((A x).map (starRingEnd ℂ)).conjTranspose =
      (A x).conjTranspose.map (starRingEnd ℂ) := by
    apply Matrix.ext
    intro i j
    rfl
  have k : (A x).map (starRingEnd ℂ) * ((A x).map (starRingEnd ℂ)).conjTranspose = 1 := by
    rw [t,← Matrix.map_mul (f := starRingEnd ℂ),h,
      Matrix.map_one _ (map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ))]
  have d : ((A x).map (starRingEnd ℂ)).det = (A x).conjTranspose.det := by
    rw [← Matrix.det_transpose (A x).conjTranspose]
    rfl
  change Matrix.kronecker (A x) ((A x).map (starRingEnd ℂ)) *
      (Matrix.kronecker (A x) ((A x).map (starRingEnd ℂ))).conjTranspose = 1 ∧
    (Matrix.kronecker (A x) ((A x).map (starRingEnd ℂ))).det = 1
  unfold Matrix.kronecker
  constructor
  · rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,k,
      Matrix.one_kronecker_one]
  · rw [Matrix.det_kronecker,d,← mul_pow,← Matrix.det_mul,h,Matrix.det_one,one_pow]

end Butson.TensorScale.Local
