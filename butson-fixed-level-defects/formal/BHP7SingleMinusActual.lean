module

public import BHP7SingleRows

import BHP7PivotValidateSingleMinus

public section

/- Closed declarations on the same ordinal data. Each decision checks
   one row, sharing the reductions of its data across the columns. -/
namespace Butson.EightGap.Spin.Digits.Six.SingleMinus
noncomputable section

/-- Column ordering with 31 pivots followed by the five free radial coordinates. -/
private def colOrder : (Fin 31 ⊕ Fin 5) ≃ Cell := PivotIndex.e PivotIndex.singleMinus_valid
/-- The 31 radial equations selecting the square pivot block. -/
private def rowOrder : Fin 31 → Cell := PivotIndex.single PivotIndex.singleMinus_valid
/-- Inverse numerator for the 31-column radial pivot block. -/
private def N : Matrix (Fin 31) (Fin 31) Octic := PivotIndex.singleN PivotIndex.singleMinus_data
/-- Numerators expressing the five free radial columns through the pivot columns. -/
private def T : Matrix (Fin 31) (Fin 5) Octic := PivotIndex.singleT PivotIndex.singleMinus_data
/-- Common denominator of the inverse and free-column coefficients in the radial system. -/
private def scale : ℤ := SixPivotData.singleMinus.denominator

/-- Entry of the inverse numerator times the radial pivot block. -/
private def PL := SingleRows.pivotL false colOrder rowOrder N
/-- Expected pivot product, the common denominator on the diagonal and zero elsewhere. -/
private def PR := SingleRows.pivotR (r := 31) scale
/-- Product of the inverse numerator with the five selected free columns. -/
private def ML := SingleRows.middleL false colOrder rowOrder N
/-- Stored numerator for the corresponding radial free-column coefficient. -/
private def MR (i : Fin 31) (j : Fin 5) := T i j
/-- Entry of an arbitrary free radial column multiplied by the common denominator. -/
private def SL := SingleRows.schurL false colOrder scale
/-- Reconstruction of a scaled radial entry using the 31 pivot columns. -/
private def SR := SingleRows.schurR false colOrder T

private theorem checkedRow {I : Type} {n : ℕ} {L R : I → Fin n → Octic} {i : I}
    (h : RowCheck.chunk L R i 0 n = true) : RowCheck.Prefix L R i n := by
  simpa only [Nat.zero_add] using RowCheck.extend L R i 0 n (RowCheck.start L R i) h

private theorem pivot_00 : RowCheck.Prefix PL PR 0 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_01 : RowCheck.Prefix PL PR 1 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_02 : RowCheck.Prefix PL PR 2 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_03 : RowCheck.Prefix PL PR 3 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_04 : RowCheck.Prefix PL PR 4 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_05 : RowCheck.Prefix PL PR 5 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_06 : RowCheck.Prefix PL PR 6 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_07 : RowCheck.Prefix PL PR 7 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_08 : RowCheck.Prefix PL PR 8 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_09 : RowCheck.Prefix PL PR 9 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_10 : RowCheck.Prefix PL PR 10 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_11 : RowCheck.Prefix PL PR 11 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_12 : RowCheck.Prefix PL PR 12 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_13 : RowCheck.Prefix PL PR 13 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_14 : RowCheck.Prefix PL PR 14 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_15 : RowCheck.Prefix PL PR 15 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_16 : RowCheck.Prefix PL PR 16 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_17 : RowCheck.Prefix PL PR 17 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_18 : RowCheck.Prefix PL PR 18 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_19 : RowCheck.Prefix PL PR 19 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_20 : RowCheck.Prefix PL PR 20 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_21 : RowCheck.Prefix PL PR 21 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_22 : RowCheck.Prefix PL PR 22 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_23 : RowCheck.Prefix PL PR 23 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_24 : RowCheck.Prefix PL PR 24 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_25 : RowCheck.Prefix PL PR 25 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_26 : RowCheck.Prefix PL PR 26 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_27 : RowCheck.Prefix PL PR 27 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_28 : RowCheck.Prefix PL PR 28 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_29 : RowCheck.Prefix PL PR 29 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_30 : RowCheck.Prefix PL PR 30 31 :=
  checkedRow (by decide +kernel)

private theorem pivot_all : ∀ i, RowCheck.Prefix PL PR i 31 := by
  intro i
  fin_cases i
  · exact pivot_00
  · exact pivot_01
  · exact pivot_02
  · exact pivot_03
  · exact pivot_04
  · exact pivot_05
  · exact pivot_06
  · exact pivot_07
  · exact pivot_08
  · exact pivot_09
  · exact pivot_10
  · exact pivot_11
  · exact pivot_12
  · exact pivot_13
  · exact pivot_14
  · exact pivot_15
  · exact pivot_16
  · exact pivot_17
  · exact pivot_18
  · exact pivot_19
  · exact pivot_20
  · exact pivot_21
  · exact pivot_22
  · exact pivot_23
  · exact pivot_24
  · exact pivot_25
  · exact pivot_26
  · exact pivot_27
  · exact pivot_28
  · exact pivot_29
  · exact pivot_30

private theorem middle_00 : RowCheck.Prefix ML MR 0 5 :=
  checkedRow (by decide +kernel)

private theorem middle_01 : RowCheck.Prefix ML MR 1 5 :=
  checkedRow (by decide +kernel)

private theorem middle_02 : RowCheck.Prefix ML MR 2 5 :=
  checkedRow (by decide +kernel)

private theorem middle_03 : RowCheck.Prefix ML MR 3 5 :=
  checkedRow (by decide +kernel)

private theorem middle_04 : RowCheck.Prefix ML MR 4 5 :=
  checkedRow (by decide +kernel)

private theorem middle_05 : RowCheck.Prefix ML MR 5 5 :=
  checkedRow (by decide +kernel)

private theorem middle_06 : RowCheck.Prefix ML MR 6 5 :=
  checkedRow (by decide +kernel)

private theorem middle_07 : RowCheck.Prefix ML MR 7 5 :=
  checkedRow (by decide +kernel)

private theorem middle_08 : RowCheck.Prefix ML MR 8 5 :=
  checkedRow (by decide +kernel)

private theorem middle_09 : RowCheck.Prefix ML MR 9 5 :=
  checkedRow (by decide +kernel)

private theorem middle_10 : RowCheck.Prefix ML MR 10 5 :=
  checkedRow (by decide +kernel)

private theorem middle_11 : RowCheck.Prefix ML MR 11 5 :=
  checkedRow (by decide +kernel)

private theorem middle_12 : RowCheck.Prefix ML MR 12 5 :=
  checkedRow (by decide +kernel)

private theorem middle_13 : RowCheck.Prefix ML MR 13 5 :=
  checkedRow (by decide +kernel)

private theorem middle_14 : RowCheck.Prefix ML MR 14 5 :=
  checkedRow (by decide +kernel)

private theorem middle_15 : RowCheck.Prefix ML MR 15 5 :=
  checkedRow (by decide +kernel)

private theorem middle_16 : RowCheck.Prefix ML MR 16 5 :=
  checkedRow (by decide +kernel)

private theorem middle_17 : RowCheck.Prefix ML MR 17 5 :=
  checkedRow (by decide +kernel)

private theorem middle_18 : RowCheck.Prefix ML MR 18 5 :=
  checkedRow (by decide +kernel)

private theorem middle_19 : RowCheck.Prefix ML MR 19 5 :=
  checkedRow (by decide +kernel)

private theorem middle_20 : RowCheck.Prefix ML MR 20 5 :=
  checkedRow (by decide +kernel)

private theorem middle_21 : RowCheck.Prefix ML MR 21 5 :=
  checkedRow (by decide +kernel)

private theorem middle_22 : RowCheck.Prefix ML MR 22 5 :=
  checkedRow (by decide +kernel)

private theorem middle_23 : RowCheck.Prefix ML MR 23 5 :=
  checkedRow (by decide +kernel)

private theorem middle_24 : RowCheck.Prefix ML MR 24 5 :=
  checkedRow (by decide +kernel)

private theorem middle_25 : RowCheck.Prefix ML MR 25 5 :=
  checkedRow (by decide +kernel)

private theorem middle_26 : RowCheck.Prefix ML MR 26 5 :=
  checkedRow (by decide +kernel)

private theorem middle_27 : RowCheck.Prefix ML MR 27 5 :=
  checkedRow (by decide +kernel)

private theorem middle_28 : RowCheck.Prefix ML MR 28 5 :=
  checkedRow (by decide +kernel)

private theorem middle_29 : RowCheck.Prefix ML MR 29 5 :=
  checkedRow (by decide +kernel)

private theorem middle_30 : RowCheck.Prefix ML MR 30 5 :=
  checkedRow (by decide +kernel)

private theorem middle_all : ∀ i, RowCheck.Prefix ML MR i 5 := by
  intro i
  fin_cases i
  · exact middle_00
  · exact middle_01
  · exact middle_02
  · exact middle_03
  · exact middle_04
  · exact middle_05
  · exact middle_06
  · exact middle_07
  · exact middle_08
  · exact middle_09
  · exact middle_10
  · exact middle_11
  · exact middle_12
  · exact middle_13
  · exact middle_14
  · exact middle_15
  · exact middle_16
  · exact middle_17
  · exact middle_18
  · exact middle_19
  · exact middle_20
  · exact middle_21
  · exact middle_22
  · exact middle_23
  · exact middle_24
  · exact middle_25
  · exact middle_26
  · exact middle_27
  · exact middle_28
  · exact middle_29
  · exact middle_30

private theorem schur_00 : RowCheck.Prefix SL SR (0, 0) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_01 : RowCheck.Prefix SL SR (0, 1) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_02 : RowCheck.Prefix SL SR (0, 2) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_03 : RowCheck.Prefix SL SR (0, 3) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_04 : RowCheck.Prefix SL SR (0, 4) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_05 : RowCheck.Prefix SL SR (0, 5) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_06 : RowCheck.Prefix SL SR (1, 0) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_07 : RowCheck.Prefix SL SR (1, 1) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_08 : RowCheck.Prefix SL SR (1, 2) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_09 : RowCheck.Prefix SL SR (1, 3) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_10 : RowCheck.Prefix SL SR (1, 4) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_11 : RowCheck.Prefix SL SR (1, 5) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_12 : RowCheck.Prefix SL SR (2, 0) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_13 : RowCheck.Prefix SL SR (2, 1) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_14 : RowCheck.Prefix SL SR (2, 2) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_15 : RowCheck.Prefix SL SR (2, 3) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_16 : RowCheck.Prefix SL SR (2, 4) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_17 : RowCheck.Prefix SL SR (2, 5) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_18 : RowCheck.Prefix SL SR (3, 0) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_19 : RowCheck.Prefix SL SR (3, 1) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_20 : RowCheck.Prefix SL SR (3, 2) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_21 : RowCheck.Prefix SL SR (3, 3) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_22 : RowCheck.Prefix SL SR (3, 4) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_23 : RowCheck.Prefix SL SR (3, 5) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_24 : RowCheck.Prefix SL SR (4, 0) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_25 : RowCheck.Prefix SL SR (4, 1) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_26 : RowCheck.Prefix SL SR (4, 2) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_27 : RowCheck.Prefix SL SR (4, 3) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_28 : RowCheck.Prefix SL SR (4, 4) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_29 : RowCheck.Prefix SL SR (4, 5) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_30 : RowCheck.Prefix SL SR (5, 0) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_31 : RowCheck.Prefix SL SR (5, 1) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_32 : RowCheck.Prefix SL SR (5, 2) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_33 : RowCheck.Prefix SL SR (5, 3) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_34 : RowCheck.Prefix SL SR (5, 4) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_35 : RowCheck.Prefix SL SR (5, 5) 5 :=
  checkedRow (by decide +kernel)

private theorem schur_all : ∀ i, RowCheck.Prefix SL SR i 5 := by
  intro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact schur_00
  · exact schur_01
  · exact schur_02
  · exact schur_03
  · exact schur_04
  · exact schur_05
  · exact schur_06
  · exact schur_07
  · exact schur_08
  · exact schur_09
  · exact schur_10
  · exact schur_11
  · exact schur_12
  · exact schur_13
  · exact schur_14
  · exact schur_15
  · exact schur_16
  · exact schur_17
  · exact schur_18
  · exact schur_19
  · exact schur_20
  · exact schur_21
  · exact schur_22
  · exact schur_23
  · exact schur_24
  · exact schur_25
  · exact schur_26
  · exact schur_27
  · exact schur_28
  · exact schur_29
  · exact schur_30
  · exact schur_31
  · exact schur_32
  · exact schur_33
  · exact schur_34
  · exact schur_35

/-- Exact radial pivot identities with rank 31, nullity five and scale 192. -/
def actual : SingleTicket false 31 5 192 := by
  have hs : scale = (192 : ℤ) := by
    unfold scale
    rw [PivotIndex.singleMinus_denominator]; norm_num
  rw [← hs]
  exact SingleRows.fromRows false scale colOrder rowOrder N T pivot_all middle_all schur_all

end
end Butson.EightGap.Spin.Digits.Six.SingleMinus
