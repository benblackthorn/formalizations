module

public import BHP7PivotMatrix
public import BHP7SixPivotJointMinus

public section

namespace Butson.EightGap.PivotIndex
open Butson.EightGap.SixPivotData

theorem jointMinus_valid : Valid jointMinus 144 34 2 := by decide

theorem jointMinus_inverse : Checked jointMinus.inverseNumerator 34 34 true := by decide +kernel

theorem jointMinus_schur : Checked jointMinus.schurNumerator 34 2 true := by decide

theorem jointMinus_data : JointData jointMinus 34 2 :=
  ⟨jointMinus_inverse, jointMinus_schur⟩

end Butson.EightGap.PivotIndex
