module

public import BHP3DiagonalActual
public import Mathlib.Data.Matrix.Mul

public section

/- Conjugation of the full linear commutant with differently
indexed, two-sided basis matrices. No claim about the joint algebra. -/
namespace BHP3Rect.Spectrum.Listed

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Linear subspace of matrices commuting with `A`. -/
@[expose] def commuting (A : Matrix I I ℂ) : Submodule ℂ (Matrix I I ℂ) where
  carrier := {T | A*T = T*A}
  zero_mem' := by show A*0 = 0*A; rw [Matrix.mul_zero,Matrix.zero_mul]
  add_mem' := by
    intro T U h k
    change A*T = T*A at h
    change A*U = U*A at k
    change A*(T+U) = (T+U)*A
    rw [Matrix.mul_add, Matrix.add_mul, h, k]
  smul_mem' := by
    intro c T h
    change A*T = T*A at h
    change A*(c • T) = (c • T)*A
    rw [Matrix.mul_smul, Matrix.smul_mul, h]

variable {A : Matrix I I ℂ} {B : Matrix J J ℂ}
  {E : Matrix I J ℂ} {D : Matrix J I ℂ}

private theorem carry (ha : A*E = E*B) (hb : B*D = D*A)
    (T : Matrix I I ℂ) (h : A*T = T*A) :
    B * (D*T*E) = (D*T*E) * B := by
  rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc B, hb, Matrix.mul_assoc D A T, h]
  simp only [Matrix.mul_assoc, ha]

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
private theorem recover (he : E*D = 1) (T : Matrix I I ℂ) : E * (D*T*E) * D = T := by
  simp only [Matrix.mul_assoc, he, Matrix.mul_one]
  rw [← Matrix.mul_assoc, he, Matrix.one_mul]

theorem reversed (he : E*D = 1) (hd : D*E = 1) (ha : A*E = E*B) : B*D = D*A := by
  calc
    _ = D * (E*B) * D := by rw [← Matrix.mul_assoc D E, hd, Matrix.one_mul]
    _ = _ := by rw [← ha, Matrix.mul_assoc, Matrix.mul_assoc, he, Matrix.mul_one]

/-- Transport the commutant across an invertible intertwiner. -/
noncomputable def conjugate (he : E*D = 1) (hd : D*E = 1) (ha : A*E = E*B) :
    commuting A ≃ₗ[ℂ] commuting B where
  toFun T := ⟨D*T.1*E,carry ha (reversed he hd ha) T.1 T.2⟩
  invFun T := ⟨E*T.1*D,carry (reversed he hd ha) ha T.1 T.2⟩
  left_inv T := Subtype.ext (recover he T.1)
  right_inv T := Subtype.ext (recover hd T.1)
  map_add' T U := by
    apply Subtype.ext
    change D*(T.1+U.1)*E = D*T.1*E + D*U.1*E
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c T := by
    apply Subtype.ext
    change D*(c • T.1)*E = c • (D*T.1*E)
    rw [Matrix.mul_smul, Matrix.smul_mul]

end BHP3Rect.Spectrum.Listed
