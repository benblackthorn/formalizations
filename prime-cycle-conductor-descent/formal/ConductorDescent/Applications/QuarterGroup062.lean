module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparison 63

The receipts for 6 parents give 19874 records in all.
The real comparison retains 8 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 63. -/
@[expose]
noncomputable def panel62 : Group := groups2.getD 15 ([],[])

/-- Suggested receipts and ordered entries for comparison 63. -/
noncomputable def plan62 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 15 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts62_0 : Batch panel62 plan62.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts62_2 : Batch panel62 plan62.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts62_4 : Batch panel62 plan62.1 4 6 :=
  batch (by decide +kernel)

theorem paid62 : Paid panel62 plan62.1 := by
  have v1 := receipts62_0.join receipts62_2
  have v2 := v1.join receipts62_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section62_0 :
    Region panel62 plan62.1 0 832513684474 15000 :=
  checked_empty (bank plan62 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section62_1 :
    Region panel62 plan62.1 832513684474 1099511627775 4874 :=
  checked_empty (bank plan62 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut62 : Shut panel62 := by
  have s1 := Scalar.Cover.join section62_0 section62_1 (by decide) (by decide)
  exact finish paid62 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
