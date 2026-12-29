module

public import BHP3GaussCubic
public import BHP3CubicProducts


public section

/- The coefficient 2 on the normalized characteristic polynomial is
the one in generic2/special2. It is not the 3-dimensional determinant
scaling factor 8. No field assumption is needed. -/
namespace BHP3Rect.Gauss
open Polynomial BHP3CRT.Cubic

variable {R : Type*} [CommRing R] {h t : R}

private theorem scaled (hh : 2*h = 1) (A : Matrix (Fin 3) (Fin 3) R) (x : R) :
    (Matrix.scalar (Fin 3) (2*x) - A).det =
      8 * (Matrix.scalar (Fin 3) x - h • A).det := by
  have he : Matrix.scalar (Fin 3) (2*x) - A =
      (2 : R) • (Matrix.scalar (Fin 3) x - h • A) := by
    rw [smul_sub, smul_smul, hh, one_smul, two_smul, two_mul, map_add]
  rw [he, Matrix.det_smul, Fintype.card_fin]; ring1

private theorem cancel_four (hh : 2*h = 1) {a b : R} (he : 8*a = 4*b) : 2*a = b := by
  linear_combination h^2 * he - ((2*h+1)*(2*a-b)) * hh

theorem generic_half (hh : 2*h = 1) (ht : t^5 = 1) (x : R) :
    2 * (Matrix.scalar (Fin 3) x - h • genericBlock t).det = generic2 t x := by
  apply cancel_four hh
  rw [← scaled hh, generic_pencil, ht, sub_self, mul_zero, add_zero]
  unfold generic2
  ring1

theorem special_half (hh : 2*h = 1) (ht : t^5 = 1) (x : R) :
    2 * (Matrix.scalar (Fin 3) x - h • specialBlock t).det = special2 t x := by
  apply cancel_four hh
  rw [← scaled hh, special_pencil, ht, sub_self, mul_zero, add_zero]
  unfold special2
  ring1

private theorem polynomial_scale (a : R) (A : Matrix (Fin 3) (Fin 3) R) :
    (a • A).map (C : R →+* R[X]) = C a • A.map (C : R →+* R[X]) := by
  apply Matrix.ext
  intro i j
  change C (a * A i j) = C a * C (A i j)
  rw [map_mul]

theorem normalized_cubics (hh : 2*h = 1) (ht : t^5 = 1) :
    2 * (h • genericBlock t).charpoly = generic2 (C t) X ∧
    2 * (h • specialBlock t).charpoly = special2 (C t) X := by
  have hc : 2 * (C h : R[X]) = 1 := by
    simpa [map_ofNat] using congrArg (fun r : R => (C r : R[X])) hh
  have hd : (C t : R[X])^5 = 1 := by rw [← map_pow, ht, map_one]
  constructor
  · rw [poly_pencil, polynomial_scale, map_generic]
    exact generic_half hc hd X
  · rw [poly_pencil, polynomial_scale, map_special]
    exact special_half hc hd X

-- t is the generic parameter. The matching special parameter is t^4.

end BHP3Rect.Gauss
