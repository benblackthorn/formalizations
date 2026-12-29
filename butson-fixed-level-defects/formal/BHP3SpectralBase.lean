module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

public section

/- Two explicit bases of the same cardinality. In particular this
works when the labels on the two axes are different types. -/
namespace BHP3Rect.Spectrum

variable {K I J : Type*} [CommRing K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem transported (hc : Fintype.card I = Fintype.card J)
    {A : Matrix I I K} {B : Matrix J J K} {E : Matrix I J K} {D : Matrix J I K}
    (he : E * D = 1) (hd : D * E = 1) (hab : A * E = E * B) :
    A.charpoly = B.charpoly := by
  have h := Matrix.charpoly_mul_comm_of_le E (D * A) (le_of_eq hc.symm)
  rw [← Matrix.mul_assoc E D A, he, Matrix.one_mul, Matrix.mul_assoc D A E,
    hab, ← Matrix.mul_assoc D E B, hd, Matrix.one_mul, hc, Nat.sub_self, pow_zero, one_mul] at h
  exact h

theorem product (B : J → Matrix I I K) :
    (Matrix.blockDiagonal B).charpoly = ∏ j, (B j).charpoly := by
  have hm : (Matrix.blockDiagonal B).charmatrix =
      Matrix.blockDiagonal (fun j => (B j).charmatrix) := by
    apply Matrix.ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    by_cases h : j = l
    · subst l
      simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    · simp [Matrix.blockDiagonal_apply', h]
  rw [Matrix.charpoly, hm, Matrix.det_blockDiagonal]; rfl

omit [Fintype I] [DecidableEq I] in
theorem by_action {A B : Matrix I J K} (h : ∀ v, A.mulVec v = B.mulVec v) : A = B := by
  apply Matrix.ext
  intro i j
  have ht := h (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at ht
  exact congrFun ht i

end BHP3Rect.Spectrum
