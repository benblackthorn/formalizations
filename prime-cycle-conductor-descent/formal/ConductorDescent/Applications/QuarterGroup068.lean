module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 69 through 73

The receipts for 18 parents give 40431 records in all.
The real comparison retains 0 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 69. -/
@[expose]
noncomputable def panel68 : Group := groups3.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 69. -/
noncomputable def plan68 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts68_0 : Batch panel68 plan68.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts68_2 : Batch panel68 plan68.1 2 4 :=
  batch (by decide +kernel)

theorem paid68 : Paid panel68 plan68.1 := by
  have v1 := receipts68_0.join receipts68_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section68_0 :
    Region panel68 plan68.1 0 1099511627775 8527 :=
  checked_empty (bank plan68 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut68 : Shut panel68 :=
  finish paid68 section68_0 (by decide +kernel)

/-- The two sides in comparison 70. -/
@[expose]
noncomputable def panel69 : Group := groups3.getD 6 ([],[])

/-- Suggested receipts and ordered entries for comparison 70. -/
noncomputable def plan69 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 6 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts69_0 : Batch panel69 plan69.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts69_2 : Batch panel69 plan69.1 2 4 :=
  batch (by decide +kernel)

theorem paid69 : Paid panel69 plan69.1 := by
  have v1 := receipts69_0.join receipts69_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section69_0 :
    Region panel69 plan69.1 0 1099511627775 8515 :=
  checked_empty (bank plan69 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut69 : Shut panel69 :=
  finish paid69 section69_0 (by decide +kernel)

/-- The two sides in comparison 71. -/
@[expose]
noncomputable def panel70 : Group := groups3.getD 7 ([],[])

/-- Suggested receipts and ordered entries for comparison 71. -/
noncomputable def plan70 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 7 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts70_0 : Batch panel70 plan70.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts70_2 : Batch panel70 plan70.1 2 4 :=
  batch (by decide +kernel)

theorem paid70 : Paid panel70 plan70.1 := by
  have v1 := receipts70_0.join receipts70_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section70_0 :
    Region panel70 plan70.1 0 1099511627775 8601 :=
  checked_empty (bank plan70 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut70 : Shut panel70 :=
  finish paid70 section70_0 (by decide +kernel)

/-- The two sides in comparison 72. -/
@[expose]
noncomputable def panel71 : Group := groups3.getD 8 ([],[])

/-- Suggested receipts and ordered entries for comparison 72. -/
noncomputable def plan71 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 8 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts71_0 : Batch panel71 plan71.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts71_2 : Batch panel71 plan71.1 2 4 :=
  batch (by decide +kernel)

theorem paid71 : Paid panel71 plan71.1 := by
  have v1 := receipts71_0.join receipts71_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section71_0 :
    Region panel71 plan71.1 0 1099511627775 8547 :=
  checked_empty (bank plan71 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut71 : Shut panel71 :=
  finish paid71 section71_0 (by decide +kernel)

/-- The two sides in comparison 73. -/
@[expose]
noncomputable def panel72 : Group := groups3.getD 9 ([],[])

/-- Suggested receipts and ordered entries for comparison 73. -/
noncomputable def plan72 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 9 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts72_0 : Batch panel72 plan72.1 0 2 :=
  batch (by decide +kernel)

theorem paid72 : Paid panel72 plan72.1 := by
  exact paid receipts72_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section72_0 :
    Region panel72 plan72.1 0 1099511627775 6241 :=
  checked_empty (bank plan72 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut72 : Shut panel72 :=
  finish paid72 section72_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
