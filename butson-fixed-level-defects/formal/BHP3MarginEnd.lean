module

public import BHP3CenterConjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin

public section

/- Pointwise centralizer of a complex-linear endomorphism.
It is not required to commute with any second generator. -/
namespace BHP3Rect.Spectrum.Listed

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Endomorphisms commuting with a fixed linear action. -/
@[expose] def endSpace (B : V →ₗ[ℂ] V) : Submodule ℂ (V →ₗ[ℂ] V) where
  carrier := {T | ∀ y, B (T y) = T (B y)}
  zero_mem' := by
    intro y
    change B 0 = 0
    exact map_zero _
  add_mem' := by
    intro T U h k y
    change B (T y + U y) = T (B y) + U (B y)
    rw [map_add, h y, k y]
  smul_mem' := by
    intro c T h y
    change B (c • T y) = c • T (B y)
    rw [map_smul, h y]

theorem end_iff (B T : V →ₗ[ℂ] V) :
    T ∈ endSpace B ↔ ∀ y, B (T y) = T (B y) := Iff.rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem lin_iff (B T : Matrix I I ℂ) :
    Matrix.toLin' T ∈ endSpace (Matrix.toLin' B) ↔ T ∈ commuting B := by
  rw [end_iff]
  change _ ↔ B*T = T*B
  constructor
  · intro h
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul]
    exact LinearMap.ext h
  · intro e y
    have h := congrArg (fun M : Matrix I I ℂ => Matrix.toLin' M) e
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul] at h
    exact congrArg (fun T : (I → ℂ) →ₗ[ℂ] (I → ℂ) => T y) h

/-- Convert a commuting matrix to its linear map and back. -/
noncomputable def linComm (B : Matrix I I ℂ) :
    commuting B ≃ₗ[ℂ] endSpace (Matrix.toLin' B) where
  toFun T := ⟨Matrix.toLin' T.val,(lin_iff B _).mpr T.property⟩
  invFun U := ⟨Matrix.toLin'.symm U.val,(lin_iff B _).mp (by
    rw [Matrix.toLin'.apply_symm_apply]
    exact U.property)⟩
  left_inv T := Subtype.ext (Matrix.toLin'.symm_apply_apply T.val)
  right_inv U := Subtype.ext (Matrix.toLin'.apply_symm_apply U.val)
  map_add' T U := Subtype.ext (map_add Matrix.toLin' T.val U.val)
  map_smul' c T := Subtype.ext (map_smul Matrix.toLin' c T.val)

end BHP3Rect.Spectrum.Listed
