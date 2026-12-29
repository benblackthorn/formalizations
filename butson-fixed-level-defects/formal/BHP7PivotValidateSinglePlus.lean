module

public import BHP7PivotMatrix
public import BHP7SixPivotSinglePlus

public section

namespace Butson.EightGap.PivotIndex
open Butson.EightGap.SixPivotData

theorem singlePlus_valid : Valid singlePlus 36 21 15 := by decide

theorem singlePlus_inverse : Checked singlePlus.inverseNumerator 21 21 false := by decide +kernel

theorem singlePlus_schur : Checked singlePlus.schurNumerator 21 15 false := by decide

theorem singlePlus_data : SingleData singlePlus 21 15 :=
  ⟨singlePlus_inverse, singlePlus_schur⟩

theorem singlePlus_denominator : singlePlus.denominator = 24 := by decide

end Butson.EightGap.PivotIndex
