module

public import BHP7PivotMatrix
public import BHP7SixPivotJointPlus

public section

namespace Butson.EightGap.PivotIndex
open Butson.EightGap.SixPivotData

theorem jointPlus_valid : Valid jointPlus 144 24 12 := by decide

theorem jointPlus_inverse : Checked jointPlus.inverseNumerator 24 24 true := by decide +kernel

theorem jointPlus_schur : Checked jointPlus.schurNumerator 24 12 true := by decide

theorem jointPlus_data : JointData jointPlus 24 12 :=
  ⟨jointPlus_inverse, jointPlus_schur⟩

end Butson.EightGap.PivotIndex
