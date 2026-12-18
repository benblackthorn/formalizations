module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 79 through 81

The receipts for 10 parents give 32062 records in all.
The real comparison retains 2 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 79. -/
@[expose]
noncomputable def panel78 : Group := groups3.getD 15 ([],[])

/-- Suggested receipts and ordered entries for comparison 79. -/
noncomputable def plan78 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 15 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts78_0 : Batch panel78 plan78.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts78_2 : Batch panel78 plan78.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts78_4 : Batch panel78 plan78.1 4 6 :=
  batch (by decide +kernel)

theorem paid78 : Paid panel78 plan78.1 := by
  have v1 := receipts78_0.join receipts78_2
  have v2 := v1.join receipts78_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section78_0 :
    Region panel78 plan78.1 0 869791596080 15000 :=
  checked_empty (bank plan78 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section78_1 :
    Region panel78 plan78.1 869791596080 1099511627775 4010 :=
  checked_empty (bank plan78 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut78 : Shut panel78 := by
  have s1 := Scalar.Cover.join section78_0 section78_1 (by decide) (by decide)
  exact finish paid78 s1 (by decide +kernel)

/-- The two sides in comparison 80. -/
@[expose]
noncomputable def panel79 : Group := groups3.getD 16 ([],[])

/-- Suggested receipts and ordered entries for comparison 80. -/
noncomputable def plan79 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 16 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts79_0 : Batch panel79 plan79.1 0 2 :=
  batch (by decide +kernel)

theorem paid79 : Paid panel79 plan79.1 := by
  exact paid receipts79_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section79_0 :
    Region panel79 plan79.1 0 1099511627775 7266 :=
  checked_empty (bank plan79 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut79 : Shut panel79 :=
  finish paid79 section79_0 (by decide +kernel)

/-- The two sides in comparison 81. -/
@[expose]
noncomputable def panel80 : Group := groups3.getD 17 ([],[])

/-- Suggested receipts and ordered entries for comparison 81. -/
noncomputable def plan80 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 17 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts80_0 : Batch panel80 plan80.1 0 2 :=
  batch (by decide +kernel)

theorem paid80 : Paid panel80 plan80.1 := by
  exact paid receipts80_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section80_0 :
    Region panel80 plan80.1 0 1099511627775 5786 :=
  checked_empty (bank plan80 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut80 : Shut panel80 :=
  finish paid80 section80_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
