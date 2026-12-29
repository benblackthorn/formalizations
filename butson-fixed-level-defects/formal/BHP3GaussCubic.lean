module

public import BHP3GaussAddresses
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

public section

/- Both blocks are 2B, not B. Retain the correction ideal explicitly,
so the only use of t^5 = 1 is visible in the two polynomial formulas. -/
namespace BHP3Rect.Gauss
open Polynomial

variable {R : Type*} [CommRing R]

theorem generic_pencil (t y : R) :
    (Matrix.scalar (Fin 3) y - genericBlock t).det =
      y^3 - (t+t^2)*y^2 - 2*(t+t^2)*y + 8*t^3 +
        (6*t^3 - (t^3 + 2*t)*y)*(t^5 - 1) := by
  rw [Matrix.scalar_apply, Matrix.det_fin_three]
  simp [genericBlock]; ring1

theorem special_pencil (t y : R) :
    (Matrix.scalar (Fin 3) y - specialBlock t).det =
      y^3 - (t+t^2)*y^2 - 2*(1+t^4)*y + 8*t +
        (6*t - t^3*y)*(t^5 - 1) := by
  rw [Matrix.scalar_apply, Matrix.det_fin_three]
  simp [specialBlock]; ring1

theorem poly_pencil (A : Matrix (Fin 3) (Fin 3) R) :
    A.charpoly = (Matrix.scalar (Fin 3) (X : R[X]) - A.map (C : R →+* R[X])).det := by
  unfold Matrix.charpoly
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  rw [Matrix.charmatrix_apply, Matrix.scalar_apply, Matrix.sub_apply]; rfl

end BHP3Rect.Gauss
