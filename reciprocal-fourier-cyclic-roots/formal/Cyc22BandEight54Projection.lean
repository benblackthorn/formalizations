module

public import Cyc22BandEight54Split

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators

noncomputable section

local notation "F₁₁" => ZMod 11
local notation "R₉" => ZMod 99991

/-- Eight-by-eight matrix over the projection coefficient ring. -/
abbrev ProjectionMatrix := Matrix (Fin 8) (Fin 8) R₉
/-- Five projected entries for each residue modulo eleven. -/
abbrev ProjectionRows := F₁₁ → Fin 5 → R₉

/-- Long word projected onto one of the first five columns. -/
@[expose] def projectedLong (k : Fin 96) (T : ProjectionMatrix) (x : F₁₁) (j : Fin 5) :
    R₉ := ∑ l : Fin 8,longWord k x l * T l (j.castAdd 3)

/-- Short word projected onto a transform column. -/
@[expose] def projectedShort (k : Fin 96) (s : Fin 2) (T : ProjectionMatrix)
    (i : Fin 3) (j : Fin 8) :
    R₉ := ∑ l : Fin 8,shortWord k s i l * T l j

/-- Five projected rows chosen by the long residue tuple. -/
@[expose] def smallBank (J : ProjectionRows) (r : Fin 462) :
    Matrix (Fin 5) (Fin 5) R₉ :=
  fun i j => J (longValues r i : F₁₁) j

/-- Right multiplication puts the three signed short equations in
the form [0 I]. If the starting determinant vanishes, so does the
projected five-minor. Invertibility of T is not assumed or needed. -/
theorem project_zero (k : Fin 96) (s : Fin 2) (r : Fin 462) (T : ProjectionMatrix)
    (J : ProjectionRows) (hl : ∀ x j, projectedLong k T x j = J x j)
    (hs : ∀ (i : Fin 3) (j : Fin 5), projectedShort k s T i (Fin.castAdd 3 j) = 0)
    (hi : ∀ i j : Fin 3, projectedShort k s T i (Fin.natAdd 5 j) = if i = j then 1 else 0)
    (hz : (bank (88737 : R₉) (rows s r) (columns k)).det = 0) :
    (smallBank J r).det = 0 := by
  let A := bank (88737 : R₉) (rows s r) (columns k)
  let e : Fin 5 ⊕ Fin 3 ≃ Fin 8 := finSumFinEquiv
  let B : Matrix (Fin 5) (Fin 3) R₉ :=
    fun i j => (A*T) (i.castAdd 3) (Fin.natAdd 5 j)
  have h : (A*T).submatrix e e = Matrix.fromBlocks (smallBank J r) B 0 1 := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · change (A*T) (i.castAdd 3) (j.castAdd 3) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₁₁]
      simpa only [A,bank_long,smallBank,projectedLong] using hl (longValues r i : F₁₁) j
    · rfl
    · change (A*T) (Fin.natAdd 5 i) (j.castAdd 3) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      simpa only [A,bank_short,projectedShort] using hs i j
    · change (A*T) (Fin.natAdd 5 i) (Fin.natAdd 5 j) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₂,Matrix.one_apply]
      simpa only [A,bank_short,projectedShort] using hi i j
  have z : (A*T).det = 0 := by rw [Matrix.det_mul,show A.det = 0 from hz,zero_mul]
  rw [← Matrix.det_submatrix_equiv_self e,h,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,mul_one] at z
  exact z

/-- Explicit six-term expansion of a three-by-three determinant. -/
@[expose] def projectedDetThree (A : Matrix (Fin 3) (Fin 3) R₉) : R₉ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
  - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
  + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

theorem projectedDetThree_eq (A : Matrix (Fin 3) (Fin 3) R₉) : projectedDetThree A = A.det :=
  (Matrix.det_fin_three A).symm

/-- In the first five candidate rows the projection is the identity.
Skip a summand only once its *actual* entry is zero. -/
@[expose] def detFour (A : Matrix (Fin 4) (Fin 4) R₉) : R₉ :=
  ∑ j : Fin 4, if A 0 j = 0 then 0 else
    (-1 : R₉)^j.val * A 0 j * projectedDetThree (A.submatrix Fin.succ j.succAbove)

theorem detFour_eq (A : Matrix (Fin 4) (Fin 4) R₉) : detFour A = A.det := by
  rw [Matrix.det_succ_row_zero,detFour]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A 0 j = 0
  · rw [ite_eq_left h,h,mul_zero,zero_mul]
  · rw [ite_eq_right h,projectedDetThree_eq]

/-- Five-by-five determinant expanded along the first row with zero terms skipped. -/
@[expose] def detFive (A : Matrix (Fin 5) (Fin 5) R₉) : R₉ :=
  ∑ j : Fin 5, if A 0 j = 0 then 0 else
    (-1 : R₉)^j.val * A 0 j * detFour (A.submatrix Fin.succ j.succAbove)

theorem detFive_eq (A : Matrix (Fin 5) (Fin 5) R₉) : detFive A = A.det := by
  rw [Matrix.det_succ_row_zero,detFive]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A 0 j = 0
  · rw [ite_eq_left h,h,mul_zero,zero_mul]
  · rw [ite_eq_right h,detFour_eq]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
