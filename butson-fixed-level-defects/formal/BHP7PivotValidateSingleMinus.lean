module

public import BHP7PivotMatrix
public import BHP7SixPivotSingleMinus

public section

namespace Butson.EightGap.PivotIndex
open Butson.EightGap.SixPivotData

theorem singleMinus_valid : Valid singleMinus 36 31 5 := by decide

theorem singleMinus_inverse : Checked singleMinus.inverseNumerator 31 31 false := by decide +kernel

theorem singleMinus_schur : Checked singleMinus.schurNumerator 31 5 false := by decide

theorem singleMinus_data : SingleData singleMinus 31 5 :=
  ⟨singleMinus_inverse, singleMinus_schur⟩

theorem singleMinus_denominator : singleMinus.denominator = 192 := by decide

end Butson.EightGap.PivotIndex
