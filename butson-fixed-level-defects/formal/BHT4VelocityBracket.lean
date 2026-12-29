module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Exponential

public section

/- Rectangular diagonal bases. The second direction uses B E, L B⁻¹,
   not the untransformed basis and not a pointwise exponential of a matrix. -/
namespace BHT4Block.Velocity

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Conjugate the diagonal of `v` by the given synthesis and analysis matrices. -/
@[expose] noncomputable def slice (E : Matrix I J ℂ) (L : Matrix J I ℂ) (v : J → ℂ) :
    Matrix I I ℂ := E * Matrix.diagonal v * L

private theorem diagonal_transfer (v : J → ℂ) (f : ℂ → ℂ) (T : Matrix J J ℂ)
    (h : Matrix.diagonal v * T = T * Matrix.diagonal v) :
    Matrix.diagonal (fun j => f (v j)) * T = T * Matrix.diagonal (fun j => f (v j)) := by
  apply Matrix.ext
  intro i j
  have e := congrArg (fun M : Matrix J J ℂ => M i j) h
  change (Matrix.diagonal v * T) i j = (T * Matrix.diagonal v) i j at e
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (T i j)] at e ⊢
  by_cases t : T i j = 0
  · rw [t, mul_zero, mul_zero]
  · rw [mul_right_cancel₀ t e]

theorem slice_transfer {E : Matrix I J ℂ} {L : Matrix J I ℂ}
    (front : E*L = 1) (back : L*E = 1)
    {v : J → ℂ} (f : ℂ → ℂ) {T : Matrix I I ℂ}
    (h : slice E L v * T = T * slice E L v) :
    slice E L (fun j => f (v j)) * T = T * slice E L (fun j => f (v j)) := by
  have left : L * slice E L v = Matrix.diagonal v * L := by
    rw [slice, ← Matrix.mul_assoc, ← Matrix.mul_assoc, back, Matrix.one_mul]
  have right : slice E L v * E = E * Matrix.diagonal v := by
    rw [slice, Matrix.mul_assoc _ L E, back, Matrix.mul_one]
  have mid : Matrix.diagonal v * (L*T*E) = (L*T*E) * Matrix.diagonal v := by
    have e := congrArg (fun M : Matrix I I ℂ => L*M*E) h
    change L * (slice E L v * T) * E = L * (T * slice E L v) * E at e
    rw [← Matrix.mul_assoc L, left, ← Matrix.mul_assoc L T,
      Matrix.mul_assoc (L*T) (slice E L v), right] at e
    simpa only [Matrix.mul_assoc] using e
  have k := congrArg (fun M : Matrix J J ℂ => E*M*L)
    (diagonal_transfer v f (L*T*E) mid)
  simp only [Matrix.mul_assoc, front, Matrix.mul_one] at k
  rw [← Matrix.mul_assoc E L, front, Matrix.one_mul] at k
  simpa only [slice, Matrix.mul_assoc] using k

theorem moved (E : Matrix I J ℂ) (L : Matrix J I ℂ) (B : Matrix I I ℂ)
    (w : J → ℂ) :
    slice (B*E) (L*B⁻¹) w = B * slice E L w * B⁻¹ := by
  simp only [slice, Matrix.mul_assoc]

theorem bracket_nonzero {E : Matrix I J ℂ} {L : Matrix J I ℂ}
    (front : E*L = 1) (back : L*E = 1) {B : Matrix I I ℂ}
    (unitB : IsUnit B.det) (v : J → ℂ)
    (bad : let D := slice E L (fun j => Complex.exp (v j));
           D * (B * D * B⁻¹) ≠ (B * D * B⁻¹) * D) :
    let X := slice E L v
    let Y := B * X * B⁻¹
    X*Y - Y*X ≠ 0 := by
  have front' : (B*E) * (L*B⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc E L, front, Matrix.one_mul,
      Matrix.mul_nonsing_inv B unitB]
  have back' : (L*B⁻¹) * (B*E) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹ B,
      Matrix.nonsing_inv_mul B unitB, Matrix.one_mul, back]
  dsimp only at bad ⊢
  intro zero
  have xy := sub_eq_zero.mp zero
  have dy := slice_transfer front back Complex.exp xy
  rw [← moved E L B v] at dy
  have gd := slice_transfer front' back' Complex.exp dy.symm
  rw [moved] at gd
  exact bad gd.symm

end BHT4Block.Velocity
