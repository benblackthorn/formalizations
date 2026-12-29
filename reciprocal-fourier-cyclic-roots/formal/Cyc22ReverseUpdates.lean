module

public import Cyc22ReverseOverlapRoots
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
open scoped BigOperators
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- A column given by a cubic in the four row parameters contributes just
    the coefficient at its own index. Distinctness of the rows is not needed. -/
theorem cubic_column (Z : Fin 4 → F) (j : Fin 4) (v : Fin 4 → F) (a b c d : F)
    (h : ∀ i, v i = a + b*Z i + c*Z i^2 + d*Z i^3) :
    ((Matrix.vandermonde Z).updateCol j v).det =
      (if j = 0 then a else if j = 1 then b else if j = 2 then c else d) *
        (Matrix.vandermonde Z).det := by
  let u : Fin 4 → F := fun k =>
    if k = 0 then a else if k = 1 then b else if k = 2 then c else d
  have sum4 (f : Fin 4 → F) : ∑ k, f k = f 0 + (f 1 + (f 2 + f 3)) := by
    simp [Fin.sum_univ_succ]
  have hv : v = fun i => ∑ k, u k • (Matrix.vandermonde Z) i k := by
    funext i
    rw [h i,sum4]
    simp only [Matrix.vandermonde_apply,smul_eq_mul]
    change a + b*Z i + c*Z i^2 + d*Z i^3 =
      a*Z i^0 + (b*Z i^1 + (c*Z i^2 + d*Z i^3))
    ring
  rw [hv]
  simpa only [smul_eq_mul] using Matrix.det_updateCol_sum (Matrix.vandermonde Z) j u

theorem update_two (Z : Fin 4 → F) (p : F) :
    ((Matrix.vandermonde Z).updateCol 2 (fun i => (-p / 12) * Z i ^ 4)).det =
      (p * secondE Z / 12) * (Matrix.vandermonde Z).det := by
  refine cubic_column Z 2 (fun i => (-p / 12) * Z i ^ 4)
    (p * fourthE Z / 12) (-p * thirdE Z / 12)
    (p * secondE Z / 12) (-p * firstE Z / 12) ?_
  intro i
  rw [fourth_root Z i]
  simp only [div_eq_mul_inv]
  ring

theorem update_three (Z : Fin 4 → F) (p : F) :
    ((Matrix.vandermonde Z).updateCol 3 (fun i => (-p / 20) * Z i ^ 5)).det =
      (-p * (firstE Z ^ 2 - secondE Z) / 20) * (Matrix.vandermonde Z).det := by
  refine cubic_column Z 3 (fun i => (-p / 20) * Z i ^ 5)
    (p * (firstE Z * fourthE Z) / 20)
    (-p * (firstE Z * thirdE Z - fourthE Z) / 20)
    (-p * (thirdE Z - firstE Z * secondE Z) / 20)
    (-p * (firstE Z ^ 2 - secondE Z) / 20) ?_
  intro i
  rw [fifth_root Z i]
  simp only [div_eq_mul_inv]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
