/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.EliminationCore
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The condensation identity

`condensation_int` is Sylvester's identity for an integer matrix with a nonsingular leading
block `P`: `det P` times the determinant of `P` bordered by two rows and two columns equals
`M₀₀ M₁₁ - M₁₀ M₀₁`, where `Mᵢⱼ = border₁ P B C D i j` is `P` bordered by row `i` and
column `j` alone. `quotient_of_identity` shows that the quotient instruction returns the
doubly bordered determinant with twelve units of fuel when the previous determinant is
nonzero, this identity holds and the result fits its word.
-/

public section


noncomputable section
open scoped Matrix
namespace HadamardCount.Listing.Bareiss
open Matrix Elimination
variable {s : Type*} [Fintype s] [DecidableEq s]

/-- Determinant of `P` bordered by row `i` of `C`, column `j` of `B`, and entry `(i, j)` of
`D`. -/
@[expose] def border₁ {R : Type*} [CommRing R] (P : Matrix s s R)
    (B : Matrix s (Fin 2) R) (C : Matrix (Fin 2) s R) (D : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) : R :=
  (fromBlocks P (B.submatrix id (fun _ : Fin 1 => j)) (C.submatrix (fun _ : Fin 1 => i) id)
    (D.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j))).det

private theorem border₁_ratio (P : Matrix s s ℚ) (B : Matrix s (Fin 2) ℚ)
    (C : Matrix (Fin 2) s ℚ) (D : Matrix (Fin 2) (Fin 2) ℚ) [Invertible P] (i j : Fin 2) :
    border₁ P B C D i j = P.det*(D-C*⅟P*B) i j := by
  rw [border₁,Matrix.det_fromBlocks₁₁,Matrix.det_unique (n := Fin 1)]
  congr 1

theorem condensation_rat (P : Matrix s s ℚ) (B : Matrix s (Fin 2) ℚ)
    (C : Matrix (Fin 2) s ℚ) (D : Matrix (Fin 2) (Fin 2) ℚ) (hp : P.det ≠ 0) :
    P.det*(fromBlocks P B C D).det =
      border₁ P B C D 0 0 * border₁ P B C D 1 1 -
      border₁ P B C D 1 0 * border₁ P B C D 0 1 := by
  let _ : Invertible P := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hp)
  rw [Matrix.det_fromBlocks₁₁,Matrix.det_fin_two]
  simp only [border₁_ratio]
  ring

private theorem map_big {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Matrix s s R) (B : Matrix s (Fin 2) R)
    (C : Matrix (Fin 2) s R) (D : Matrix (Fin 2) (Fin 2) R) :
    f (fromBlocks P B C D).det = (fromBlocks (P.map f) (B.map f) (C.map f) (D.map f)).det := by
  rw [f.map_det]
  exact congrArg Matrix.det (Matrix.fromBlocks_map P B C D f)

private theorem map_single {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Matrix s s R) (B : Matrix s (Fin 2) R)
    (C : Matrix (Fin 2) s R) (D : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    f (border₁ P B C D i j) = border₁ (P.map f) (B.map f) (C.map f) (D.map f) i j := by
  rw [border₁,f.map_det,border₁]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro u v
  cases u <;> cases v <;> rfl

/-- Sylvester’s determinant identity over the integers for a nonsingular preceding block. -/
theorem condensation_int (P : Matrix s s ℤ) (B : Matrix s (Fin 2) ℤ)
    (C : Matrix (Fin 2) s ℤ) (D : Matrix (Fin 2) (Fin 2) ℤ) (hp : P.det ≠ 0) :
    P.det*(fromBlocks P B C D).det =
      border₁ P B C D 0 0 * border₁ P B C D 1 1 -
      border₁ P B C D 1 0 * border₁ P B C D 0 1 := by
  let f := Int.castRingHom ℚ
  have h0 : f P.det ≠ 0 := by change ((P.det:ℤ):ℚ) ≠ 0; exact_mod_cast hp
  have h1 : (P.map f).det ≠ 0 := (f.map_det P) ▸ h0
  have inj : Function.Injective f := Int.cast_injective
  apply inj
  simp only [map_mul,map_sub,map_big,map_single]
  rw [f.map_det P]
  exact condensation_rat _ _ _ _ h1

/-- If `d` is nonzero, `p*x-a*c=d*y`, and `|y| ≤ 2^b`, then with
at least twelve units of fuel the quotient instruction returns `y`
and spends twelve units. -/
theorem quotient_of_identity {b : ℕ} (p x a c d : Word b) (y : ℤ)
    (hd : d.val ≠ 0) (h : p.val*x.val-a.val*c.val=d.val*y) (hy : y.natAbs≤2^b)
    (g : ℕ) (hg : 12≤g) :
    ((quotient p x a c d).run g).1=some ⟨y,hy⟩ ∧
    ((quotient p x a c d).run g).2.val=g-12 := by
  simp [quotient,instr,hg,h,hd,hy,Int.mul_ediv_cancel_left _ hd]

end HadamardCount.Listing.Bareiss
