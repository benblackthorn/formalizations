module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 74 through 78

The receipts for 16 parents give 44018 records in all.
The real comparison retains 4 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 74. -/
@[expose]
noncomputable def panel73 : Group := groups3.getD 10 ([],[])

/-- Suggested receipts and ordered entries for comparison 74. -/
noncomputable def plan73 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 10 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts73_0 : Batch panel73 plan73.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts73_2 : Batch panel73 plan73.1 2 4 :=
  batch (by decide +kernel)

theorem paid73 : Paid panel73 plan73.1 := by
  have v1 := receipts73_0.join receipts73_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section73_0 :
    Region panel73 plan73.1 0 1099511627775 8605 :=
  checked_empty (bank plan73 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut73 : Shut panel73 :=
  finish paid73 section73_0 (by decide +kernel)

/-- The two sides in comparison 75. -/
@[expose]
noncomputable def panel74 : Group := groups3.getD 11 ([],[])

/-- Suggested receipts and ordered entries for comparison 75. -/
noncomputable def plan74 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 11 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts74_0 : Batch panel74 plan74.1 0 2 :=
  batch (by decide +kernel)

theorem paid74 : Paid panel74 plan74.1 := by
  exact paid receipts74_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section74_0 :
    Region panel74 plan74.1 0 1099511627775 6485 :=
  checked_empty (bank plan74 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut74 : Shut panel74 :=
  finish paid74 section74_0 (by decide +kernel)

/-- The two sides in comparison 76. -/
@[expose]
noncomputable def panel75 : Group := groups3.getD 12 ([],[])

/-- Suggested receipts and ordered entries for comparison 76. -/
noncomputable def plan75 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 12 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts75_0 : Batch panel75 plan75.1 0 2 :=
  batch (by decide +kernel)

theorem paid75 : Paid panel75 plan75.1 := by
  exact paid receipts75_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section75_0 :
    Region panel75 plan75.1 0 1099511627775 7470 :=
  checked_empty (bank plan75 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut75 : Shut panel75 :=
  finish paid75 section75_0 (by decide +kernel)

/-- The two sides in comparison 77. -/
@[expose]
noncomputable def panel76 : Group := groups3.getD 13 ([],[])

/-- Suggested receipts and ordered entries for comparison 77. -/
noncomputable def plan76 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 13 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts76_0 : Batch panel76 plan76.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts76_2 : Batch panel76 plan76.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts76_4 : Batch panel76 plan76.1 4 6 :=
  batch (by decide +kernel)

theorem paid76 : Paid panel76 plan76.1 := by
  have v1 := receipts76_0.join receipts76_2
  have v2 := v1.join receipts76_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section76_0 :
    Region panel76 plan76.1 0 1099511627775 14054 :=
  checked_empty (bank plan76 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut76 : Shut panel76 :=
  finish paid76 section76_0 (by decide +kernel)

/-- The two sides in comparison 78. -/
@[expose]
noncomputable def panel77 : Group := groups3.getD 14 ([],[])

/-- Suggested receipts and ordered entries for comparison 78. -/
noncomputable def plan77 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 14 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts77_0 : Batch panel77 plan77.1 0 2 :=
  batch (by decide +kernel)

theorem paid77 : Paid panel77 plan77.1 := by
  exact paid receipts77_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section77_0 :
    Region panel77 plan77.1 0 1099511627775 7404 :=
  checked_empty (bank plan77 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut77 : Shut panel77 :=
  finish paid77 section77_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
