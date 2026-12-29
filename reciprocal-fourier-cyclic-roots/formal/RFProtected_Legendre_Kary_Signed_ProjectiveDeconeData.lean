module

public import RFProtected_Legendre_Kary_Signed_LabelledFamilyRank
public import RFProtected_Legendre_Kary_Signed_UniformRankDenseFlat
public import Mathlib.Basic.Complex.Basic

public section

/-! Labelled projective data and its literal polynomial decone. No additive
group, Fourier matrix, or arrangement length result is assumed. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Laurent.FourierNewton

/-- Vector with a single one at the selected coordinate. -/
def coordinateVector {A : Type*} (a : A) : A → ℂ := by
  classical
  exact fun b => if b = a then 1 else 0

@[simp] theorem coordinateVector_same {A : Type*} (a : A) :
    coordinateVector a a = 1 := by
  classical
  simp [coordinateVector]

theorem coordinateVector_of_ne {A : Type*} {a b : A} (h : b ≠ a) :
    coordinateVector a b = 0 := by
  classical
  simp [coordinateVector, h]

/-- Marked coordinate, label at infinity, linear forms and weights for deconing. -/
structure ProjectiveDeconeData (A : Type*) (I : Type*) where
  /-- Coordinate set to one when passing to the affine chart. -/
  coordinate : A
  /-- Label of the form at infinity. -/
  infinity : I
  /-- Linear form corresponding to each projective label. -/
  form : I → ((A → ℂ) →ₗ[ℂ] ℂ)
  /-- Complex weight assigned to each projective form. -/
  weight : I → ℂ

namespace ProjectiveDeconeData

variable {A : Type*} {I : Type*} (D : ProjectiveDeconeData A I)

/-- Dimension of the span of a selected set of central forms. -/
@[expose] def centralRank (E : Finset I) : ℕ :=
  Module.finrank ℂ (labelledSpan ℂ D.form E)

/-- Value of the chosen form on a coordinate unit vector. -/
@[expose] def coefficient (i : I) (a : A) : ℂ :=
  D.form i (coordinateVector a)

end ProjectiveDeconeData
end Legendre.Kary.Signed.Laurent.FourierNewton

end
end
