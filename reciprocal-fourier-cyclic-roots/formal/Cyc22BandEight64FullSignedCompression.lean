module

public import Cyc22BandEight64FullSignedSplit

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

local notation "L₃" => ZMod 30097

/-- Eight-by-eight transformation over the signed projection ring. -/
abbrev ProjectionMatrix := Matrix (Fin 8) (Fin 8) L₃
/-- Six projected signed entries indexed by residues modulo eleven. -/
abbrev ProjectionRows := F₁₁ → Fin 6 → L₃

/-- Zero value used in the signed recovery step. -/
@[expose] def recoveryZero : Fin 462 → Fin 67 := Function.const _ 0

/-- Long signed word projected to one of the first six coordinates. -/
@[expose] def projectedLong (k : Fin 37) (T : ProjectionMatrix) (x : F₁₁) (j : Fin 6) :
    L₃ := ∑ l : Fin 8,longWord k x l * T l (j.castAdd 2)

/-- Short signed word projected to a transform column. -/
@[expose] def projectedShort (k : Fin 37) (T : ProjectionMatrix) (i : Fin 2) (j : Fin 8) :
    L₃ := ∑ l : Fin 8,shortWord k i l * T l j

/-- Projected six-row submatrix chosen by the long values. -/
@[expose] def smallBank (J : ProjectionRows) (r : Fin 462) :
    Matrix (Fin 6) (Fin 6) L₃ :=
  fun i j => J (longValues r i : F₁₁) j

/-- Right multiplication puts the two signed dyad equations in
the form [0 I]. If the starting determinant vanishes, so does the
projected six-minor. Invertibility of T is not assumed or needed. -/
theorem project_zero (k : Fin 37) (r : Fin 462) (T : ProjectionMatrix)
    (J : ProjectionRows) (hl : ∀ x j, projectedLong k T x j = J x j)
    (hs : ∀ (i : Fin 2) (j : Fin 6), projectedShort k T i (Fin.castAdd 2 j) = 0)
    (hi : ∀ i j : Fin 2, projectedShort k T i (Fin.natAdd 6 j) = if i = j then 1 else 0)
    (hz : (bank (24530 : L₃) (rowExponents r) (columns k)).det = 0) :
    (smallBank J r).det = 0 := by
  let A := bank (24530 : L₃) (rowExponents r) (columns k)
  let e : Fin 6 ⊕ Fin 2 ≃ Fin 8 := finSumFinEquiv
  let B : Matrix (Fin 6) (Fin 2) L₃ :=
    fun i j => (A*T) (i.castAdd 2) (Fin.natAdd 6 j)
  have h : (A*T).submatrix e e = Matrix.fromBlocks (smallBank J r) B 0 1 := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · change (A*T) (i.castAdd 2) (j.castAdd 2) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₁₁]
      simpa only [A,bank_long,smallBank,projectedLong] using hl (longValues r i : F₁₁) j
    · rfl
    · change (A*T) (Fin.natAdd 6 i) (j.castAdd 2) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      simpa only [A,bank_short,projectedShort] using hs i j
    · change (A*T) (Fin.natAdd 6 i) (Fin.natAdd 6 j) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₂,Matrix.one_apply]
      simpa only [A,bank_short,projectedShort] using hi i j
  have z : (A*T).det = 0 := by rw [Matrix.det_mul,show A.det = 0 from hz,zero_mul]
  rw [← Matrix.det_submatrix_equiv_self e,h,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,mul_one] at z
  exact z

/-- Three-by-three determinant expansion over the signed projection ring. -/
@[expose] def projectedDetThree (A : Matrix (Fin 3) (Fin 3) L₃) : L₃ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
  - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
  + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

theorem projectedDetThree_eq (A : Matrix (Fin 3) (Fin 3) L₃) : projectedDetThree A = A.det :=
  (Matrix.det_fin_three A).symm

/-- In the first six candidate rows the projection is the identity.
Skip a summand only once its *actual* entry is zero. -/
@[expose] def detFour (A : Matrix (Fin 4) (Fin 4) L₃) : L₃ :=
  ∑ j : Fin 4, if A 0 j = 0 then 0 else
    (-1 : L₃)^j.val * A 0 j * projectedDetThree (A.submatrix Fin.succ j.succAbove)

theorem detFour_eq (A : Matrix (Fin 4) (Fin 4) L₃) : detFour A = A.det := by
  rw [Matrix.det_succ_row_zero,detFour]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A 0 j = 0
  · rw [ite_eq_left h,h,mul_zero,zero_mul]
  · rw [ite_eq_right h,projectedDetThree_eq]

/-- First-row expansion of a five-by-five determinant in the signed projection ring. -/
@[expose] def detFive (A : Matrix (Fin 5) (Fin 5) L₃) : L₃ :=
  ∑ j : Fin 5, if A 0 j = 0 then 0 else
    (-1 : L₃)^j.val * A 0 j * detFour (A.submatrix Fin.succ j.succAbove)

theorem detFive_eq (A : Matrix (Fin 5) (Fin 5) L₃) : detFive A = A.det := by
  rw [Matrix.det_succ_row_zero,detFive]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A 0 j = 0
  · rw [ite_eq_left h,h,mul_zero,zero_mul]
  · rw [ite_eq_right h,detFour_eq]

/-- First-row expansion of a six-by-six determinant in the signed projection ring. -/
@[expose] def detSix (A : Matrix (Fin 6) (Fin 6) L₃) : L₃ :=
  ∑ j : Fin 6, if A 0 j = 0 then 0 else
    (-1 : L₃)^j.val * A 0 j * detFive (A.submatrix Fin.succ j.succAbove)

theorem detSix_eq (A : Matrix (Fin 6) (Fin 6) L₃) : detSix A = A.det := by
  rw [Matrix.det_succ_row_zero,detSix]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A 0 j = 0
  · rw [ite_eq_left h,h,mul_zero,zero_mul]
  · rw [ite_eq_right h,detFive_eq]

theorem reject_by_projection (k : Fin 37) (T : ProjectionMatrix)
    (J : ProjectionRows)
    (hl : ∀ x j, projectedLong k T x j = J x j)
    (hs : ∀ (i : Fin 2) (j : Fin 6), projectedShort k T i (Fin.castAdd 2 j) = 0)
    (hi : ∀ i j : Fin 2, projectedShort k T i (Fin.natAdd 6 j) = if i = j then 1 else 0)
    (hc : ∀ r : Fin 462, detSix (smallBank J r) = 0 → Has k r)
    (r : Fin 462)
    (hz : (bank (24530 : L₃) (rowExponents r) (columns k)).det = 0) :
    Has k r :=
  hc r ((detSix_eq _).trans (project_zero k r T J hl hs hi hz))

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
