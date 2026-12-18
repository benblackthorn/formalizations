module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Quarter comparisons 22 through 27

The receipts for 16 parents give 46510 records in all.
The real comparison retains 18 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 22. -/
@[expose]
noncomputable def panel21 : Group := groups1.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 22. -/
noncomputable def plan21 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts21_0 : Batch panel21 plan21.1 0 2 :=
  batch (by decide +kernel)

theorem paid21 : Paid panel21 plan21.1 := by
  exact paid receipts21_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section21_0 :
    Region panel21 plan21.1 0 1099511627775 4377 :=
  checked_empty (bank plan21 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut21 : Shut panel21 :=
  finish paid21 section21_0 (by decide +kernel)

/-- The two sides in comparison 23. -/
@[expose]
noncomputable def panel22 : Group := groups1.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 23. -/
noncomputable def plan22 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts22_0 : Batch panel22 plan22.1 0 2 :=
  batch (by decide +kernel)

theorem paid22 : Paid panel22 plan22.1 := by
  exact paid receipts22_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section22_0 :
    Region panel22 plan22.1 0 1099511627775 6937 :=
  checked_empty (bank plan22 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut22 : Shut panel22 :=
  finish paid22 section22_0 (by decide +kernel)

/-- The two sides in comparison 24. -/
@[expose]
noncomputable def panel23 : Group := groups1.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 24. -/
noncomputable def plan23 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts23_0 : Batch panel23 plan23.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts23_2 : Batch panel23 plan23.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts23_4 : Batch panel23 plan23.1 4 6 :=
  batch (by decide +kernel)

theorem paid23 : Paid panel23 plan23.1 := by
  have v1 := receipts23_0.join receipts23_2
  have v2 := v1.join receipts23_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section23_0 :
    Region panel23 plan23.1 0 1099511627775 12887 :=
  checked_empty (bank plan23 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut23 : Shut panel23 :=
  finish paid23 section23_0 (by decide +kernel)

/-- The two sides in comparison 25. -/
@[expose]
noncomputable def panel24 : Group := groups1.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 25. -/
noncomputable def plan24 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts24_0 : Batch panel24 plan24.1 0 2 :=
  batch (by decide +kernel)

theorem paid24 : Paid panel24 plan24.1 := by
  exact paid receipts24_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section24_0 :
    Region panel24 plan24.1 0 1099511627775 7192 :=
  checked_empty (bank plan24 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut24 : Shut panel24 :=
  finish paid24 section24_0 (by decide +kernel)

/-- The two sides in comparison 26. -/
@[expose]
noncomputable def panel25 : Group := groups1.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 26. -/
noncomputable def plan25 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts25_0 : Batch panel25 plan25.1 0 2 :=
  batch (by decide +kernel)

theorem paid25 : Paid panel25 plan25.1 := by
  exact paid receipts25_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section25_0 :
    Region panel25 plan25.1 0 1099511627775 7538 :=
  checked_empty (bank plan25 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut25 : Shut panel25 :=
  finish paid25 section25_0 (by decide +kernel)

/-- The two sides in comparison 27. -/
@[expose]
noncomputable def panel26 : Group := groups1.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 27. -/
noncomputable def plan26 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts26_0 : Batch panel26 plan26.1 0 2 :=
  batch (by decide +kernel)

theorem paid26 : Paid panel26 plan26.1 := by
  exact paid receipts26_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section26_0 :
    Region panel26 plan26.1 0 1099511627775 7579 :=
  checked_empty (bank plan26 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut26 : Shut panel26 :=
  finish paid26 section26_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
