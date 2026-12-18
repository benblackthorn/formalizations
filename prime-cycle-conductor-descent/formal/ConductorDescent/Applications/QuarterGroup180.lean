module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange12

/-!
# Quarter comparison 181

The 14 parent receipts bound the comparison by 15477 records.
The ordered comparison retains 0 records.
None of the cross comparisons requires a further test.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 181. -/
@[expose]
noncomputable def panel180 : Group := groups12.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 181. -/
noncomputable def plan180 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups12).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts180_0 : Batch panel180 plan180.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts180_2 : Batch panel180 plan180.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts180_4 : Batch panel180 plan180.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts180_6 : Batch panel180 plan180.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts180_8 : Batch panel180 plan180.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts180_10 : Batch panel180 plan180.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts180_12 : Batch panel180 plan180.1 12 14 :=
  batch (by decide +kernel)

theorem paid180 : Paid panel180 plan180.1 := by
  have v1 := receipts180_0.join receipts180_2
  have v2 := v1.join receipts180_4
  have v3 := v2.join receipts180_6
  have v4 := v3.join receipts180_8
  have v5 := v4.join receipts180_10
  have v6 := v5.join receipts180_12
  exact paid v6 (by decide +kernel) (by decide +kernel) (by decide)

theorem section180_0 :
    Region panel180 plan180.1 0 1066083385416 15000 :=
  checked_empty (bank plan180 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section180_1 :
    Region panel180 plan180.1 1066083385416 1099511627775 477 :=
  checked_empty (bank plan180 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut180 : Shut panel180 := by
  have s1 := Scalar.Cover.join section180_0 section180_1 (by decide) (by decide)
  exact finish paid180 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
