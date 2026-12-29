module

public import BHP7JointAssemble
public import BHP7PivotValidateJointMinus

public section

noncomputable section
namespace Butson.EightGap.Spin.JointMinus
open JointRows

/- No payload or alternate coordinate decoder. Scale 288 agrees with
   the imported PivotIndex.jointMinus_denominator. -/
/-- Integral pivot matrices and column order for the radial coefficient system. -/
abbrev data : JointRows.Input false 34 2 288 :=
  ⟨PivotIndex.e PivotIndex.jointMinus_valid,
   PivotIndex.joint PivotIndex.jointMinus_valid,
   PivotIndex.jointN PivotIndex.jointMinus_data,
   PivotIndex.jointT PivotIndex.jointMinus_data⟩

/-- The two free-column comparisons at one cell and coefficient degree. -/
abbrev slot (i j : Fin 6) (k : Fin 4) : Prop :=
  RowCheck.Prefix data.schurL data.schurR (JointRows.tagged i j k) 2

end Butson.EightGap.Spin.JointMinus
end
