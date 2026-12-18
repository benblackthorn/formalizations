module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Quarter comparisons 28 through 32

The receipts for 14 parents give 39005 records in all.
The real comparison retains 12 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 28. -/
@[expose]
noncomputable def panel27 : Group := groups1.getD 6 ([],[])

/-- Suggested receipts and ordered entries for comparison 28. -/
noncomputable def plan27 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 6 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts27_0 : Batch panel27 plan27.1 0 2 :=
  batch (by decide +kernel)

theorem paid27 : Paid panel27 plan27.1 := by
  exact paid receipts27_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section27_0 :
    Region panel27 plan27.1 0 1099511627775 6381 :=
  checked_empty (bank plan27 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut27 : Shut panel27 :=
  finish paid27 section27_0 (by decide +kernel)

/-- The two sides in comparison 29. -/
@[expose]
noncomputable def panel28 : Group := groups1.getD 7 ([],[])

/-- Suggested receipts and ordered entries for comparison 29. -/
noncomputable def plan28 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 7 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts28_0 : Batch panel28 plan28.1 0 2 :=
  batch (by decide +kernel)

theorem paid28 : Paid panel28 plan28.1 := by
  exact paid receipts28_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section28_0 :
    Region panel28 plan28.1 0 1099511627775 8791 :=
  checked_empty (bank plan28 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut28 : Shut panel28 :=
  finish paid28 section28_0 (by decide +kernel)

/-- The two sides in comparison 30. -/
@[expose]
noncomputable def panel29 : Group := groups1.getD 8 ([],[])

/-- Suggested receipts and ordered entries for comparison 30. -/
noncomputable def plan29 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 8 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts29_0 : Batch panel29 plan29.1 0 2 :=
  batch (by decide +kernel)

theorem paid29 : Paid panel29 plan29.1 := by
  exact paid receipts29_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section29_0 :
    Region panel29 plan29.1 0 1099511627775 7590 :=
  checked_empty (bank plan29 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut29 : Shut panel29 :=
  finish paid29 section29_0 (by decide +kernel)

/-- The two sides in comparison 31. -/
@[expose]
noncomputable def panel30 : Group := groups1.getD 9 ([],[])

/-- Suggested receipts and ordered entries for comparison 31. -/
noncomputable def plan30 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 9 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts30_0 : Batch panel30 plan30.1 0 2 :=
  batch (by decide +kernel)

theorem paid30 : Paid panel30 plan30.1 := by
  exact paid receipts30_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section30_0 :
    Region panel30 plan30.1 0 1099511627775 6378 :=
  checked_empty (bank plan30 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut30 : Shut panel30 :=
  finish paid30 section30_0 (by decide +kernel)

/-- The two sides in comparison 32. -/
@[expose]
noncomputable def panel31 : Group := groups1.getD 10 ([],[])

/-- Suggested receipts and ordered entries for comparison 32. -/
noncomputable def plan31 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 10 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts31_0 : Batch panel31 plan31.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts31_2 : Batch panel31 plan31.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts31_4 : Batch panel31 plan31.1 4 6 :=
  batch (by decide +kernel)

theorem paid31 : Paid panel31 plan31.1 := by
  have v1 := receipts31_0.join receipts31_2
  have v2 := v1.join receipts31_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section31_0 :
    Region panel31 plan31.1 0 1099511627775 9865 :=
  checked_empty (bank plan31 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut31 : Shut panel31 :=
  finish paid31 section31_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
