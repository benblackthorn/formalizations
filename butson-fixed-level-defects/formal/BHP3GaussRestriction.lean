module

public import BHP3GaussSecond
public import Mathlib.LinearAlgebra.Matrix.Notation


public section

/- The two restricted matrices use column vectors. Their first basis
vectors are the indicated signed sums of origin-one Fourier columns.
There is no assumption about a stabilizer having eigenvalue one. -/
namespace BHP3Rect.Gauss

variable {K : Type*} [CommRing K]

theorem val_two (χ : Phase K) (v : F) : χ.val (v*2) = (χ.val v)^2 := by
  rw [mul_two, χ.add, pow_two]

theorem val_three (χ : Phase K) (v : F) : χ.val (v*3) = (χ.val v)^3 := by
  rw [show v*3 = v*2 + v by ring1, χ.add, val_two]; ring1

theorem val_four (χ : Phase K) (v : F) : χ.val (v*4) = (χ.val v)^4 := by
  rw [show v*4 = v*3 + v by ring1, χ.add, val_three]; ring1

theorem row4 (M : Matrix Bits Bits K) (x : Bits → K) (i : Bits) :
    M.mulVec x i =
      M i (false,false) * x (false,false) + M i (false,true) * x (false,true) +
      M i (true,false) * x (true,false) + M i (true,true) * x (true,true) := by
  change (∑ j : Bits, M i j * x j) = _
  have h : (Finset.univ : Finset Bits) =
      {(false,false),(false,true),(true,false),(true,true)} := by decide
  rw [h, Finset.sum_insert (by decide : (false,false) ∉
      ({(false,true),(true,false),(true,true)} : Finset Bits)),
    Finset.sum_insert (by decide : (false,true) ∉ ({(true,false),(true,true)} : Finset Bits)),
    Finset.sum_insert (by decide : (true,false) ∉ ({(true,true)} : Finset Bits)),
    Finset.sum_singleton]
  ring1

private theorem row3 (M : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) (i : Fin 3) :
    M.mulVec x i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 := by
  change (∑ j : Fin 3, M i j * x j) = _
  rw [Fin.sum_univ_three]

/-- Three-dimensional part of the generic Fourier block before the factor one half. -/
@[expose] def genericBlock (z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,z^3,-z; 2*z^3,z,z^4; -(2*z),z^4,z^2]

/-- Three-dimensional part of the special Fourier block before the factor one half. -/
@[expose] def specialBlock (z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,z^2,1; 2*z^2,z,-(z^4); 2,-(z^4),z^2]

/-- Embed a triple with opposite first two components in the four-coordinate space. -/
@[expose] def genericIn (x : Fin 3 → K) : Bits → K
  | (false,false) => x 0
  | (false,true) => -x 0
  | (true,false) => x 1
  | (true,true) => x 2

/-- Embed a triple with equal first and last components in the four-coordinate space. -/
@[expose] def specialIn (x : Fin 3 → K) : Bits → K
  | (false,false) => x 0
  | (false,true) => x 1
  | (true,false) => x 2
  | (true,true) => x 0

theorem generic_action (χ : Phase K) (v : F) (x : Fin 3 → K) :
    (normal χ v).mulVec (genericIn x) =
      genericIn ((genericBlock (χ.val v)).mulVec x) := by
  funext i
  rw [row4]
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [normal, opposite, firstPower, genericIn, row3, genericBlock,
      χ.zero, val_two, val_three, val_four] <;> ring1

theorem special_action (χ : Phase K) (v : F) (x : Fin 3 → K) :
    (specialNormal χ v).mulVec (specialIn x) =
      specialIn ((specialBlock (χ.val v)).mulVec x) := by
  funext i
  rw [row4]
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [specialNormal, opposite, secondPower, specialIn, row3, specialBlock,
      χ.zero, val_two, val_three, val_four] <;> ring1

/-- Realize a generic triple at plane frequency `(1,0)`. -/
@[expose] def genericSite (χ : Phase K) (x : Fin 3 → K) : Site → K :=
  expand χ (1,0) (genericIn x)

/-- Realize a special triple at plane frequency `(3,1)`. -/
@[expose] def specialSite (χ : Phase K) (x : Fin 3 → K) : Site → K :=
  expand χ (3,1) (specialIn x)

theorem restrictions [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1)
    (d : K) (hd : 10*d = 1) {u v : F} (hu : u*v = 1) (x : Fin 3 → K) :
    (literal χ (2*d) u).mulVec (genericSite χ x) =
        genericSite χ ((genericBlock (χ.val v)).mulVec x) ∧
    (literal χ (2*d) u).mulVec (specialSite χ x) =
        specialSite χ ((specialBlock (χ.val v)).mulVec x) := by
  constructor
  · unfold genericSite
    rw [of_gaussian χ (2*d) u (1,0) (normal χ v) (first_entry χ hn d hd hu),
      generic_action]
  · unfold specialSite
    rw [of_gaussian χ (2*d) u (3,1) (specialNormal χ v) (second_entry χ hn d hd hu),
      special_action]

end BHP3Rect.Gauss
