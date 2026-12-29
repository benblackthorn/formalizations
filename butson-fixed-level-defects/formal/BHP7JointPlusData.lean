module

public import BHP7JointAssemble
public import BHP7PivotValidateJointPlus

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

/-- Integral pivot matrices and column order for the angular coefficient system. -/
noncomputable abbrev data : JointRows.Input true 24 12 36 :=
  ⟨PivotIndex.e PivotIndex.jointPlus_valid,
   PivotIndex.joint PivotIndex.jointPlus_valid,
   PivotIndex.jointN PivotIndex.jointPlus_data,
   PivotIndex.jointT PivotIndex.jointPlus_data⟩

/-- Compare all 24 entries of one angular inverse-product row against `36I`. -/
abbrev pivotBlock (i : Fin 24) : Prop :=
  chunks24 data.pivotL (Input.pivotR 36) i

/-- Compare all twelve coefficients obtained from the selected angular rows. -/
abbrev middleBlock (i : Fin 24) : Prop :=
  chunks12 data.middleL data.middleR i

/-- Compare the twelve reconstructed entries on an arbitrary angular row. -/
abbrev schurBlock (x : JointRows.J) : Prop :=
  chunks12 data.schurL data.schurR x

end Butson.EightGap.Spin.JointPlus
