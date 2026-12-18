module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Quarter comparisons 87 through 93

The receipts for 14 parents give 45406 records in all.
The real comparison retains 2 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 87. -/
@[expose]
noncomputable def panel86 : Group := groups4.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 87. -/
noncomputable def plan86 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts86_0 : Batch panel86 plan86.1 0 2 :=
  batch (by decide +kernel)

theorem paid86 : Paid panel86 plan86.1 := by
  exact paid receipts86_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section86_0 :
    Region panel86 plan86.1 0 1099511627775 6666 :=
  checked_empty (bank plan86 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut86 : Shut panel86 :=
  finish paid86 section86_0 (by decide +kernel)

/-- The two sides in comparison 88. -/
@[expose]
noncomputable def panel87 : Group := groups4.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 88. -/
noncomputable def plan87 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts87_0 : Batch panel87 plan87.1 0 2 :=
  batch (by decide +kernel)

theorem paid87 : Paid panel87 plan87.1 := by
  exact paid receipts87_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section87_0 :
    Region panel87 plan87.1 0 1099511627775 6604 :=
  checked_empty (bank plan87 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut87 : Shut panel87 :=
  finish paid87 section87_0 (by decide +kernel)

/-- The two sides in comparison 89. -/
@[expose]
noncomputable def panel88 : Group := groups4.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 89. -/
noncomputable def plan88 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts88_0 : Batch panel88 plan88.1 0 2 :=
  batch (by decide +kernel)

theorem paid88 : Paid panel88 plan88.1 := by
  exact paid receipts88_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section88_0 :
    Region panel88 plan88.1 0 1099511627775 6533 :=
  checked_empty (bank plan88 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut88 : Shut panel88 :=
  finish paid88 section88_0 (by decide +kernel)

/-- The two sides in comparison 90. -/
@[expose]
noncomputable def panel89 : Group := groups4.getD 6 ([],[])

/-- Suggested receipts and ordered entries for comparison 90. -/
noncomputable def plan89 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 6 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts89_0 : Batch panel89 plan89.1 0 2 :=
  batch (by decide +kernel)

theorem paid89 : Paid panel89 plan89.1 := by
  exact paid receipts89_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section89_0 :
    Region panel89 plan89.1 0 1099511627775 6566 :=
  checked_empty (bank plan89 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut89 : Shut panel89 :=
  finish paid89 section89_0 (by decide +kernel)

/-- The two sides in comparison 91. -/
@[expose]
noncomputable def panel90 : Group := groups4.getD 7 ([],[])

/-- Suggested receipts and ordered entries for comparison 91. -/
noncomputable def plan90 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 7 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts90_0 : Batch panel90 plan90.1 0 2 :=
  batch (by decide +kernel)

theorem paid90 : Paid panel90 plan90.1 := by
  exact paid receipts90_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section90_0 :
    Region panel90 plan90.1 0 1099511627775 5730 :=
  checked_empty (bank plan90 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut90 : Shut panel90 :=
  finish paid90 section90_0 (by decide +kernel)

/-- The two sides in comparison 92. -/
@[expose]
noncomputable def panel91 : Group := groups4.getD 8 ([],[])

/-- Suggested receipts and ordered entries for comparison 92. -/
noncomputable def plan91 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 8 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts91_0 : Batch panel91 plan91.1 0 2 :=
  batch (by decide +kernel)

theorem paid91 : Paid panel91 plan91.1 := by
  exact paid receipts91_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section91_0 :
    Region panel91 plan91.1 0 1099511627775 6637 :=
  checked_empty (bank plan91 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut91 : Shut panel91 :=
  finish paid91 section91_0 (by decide +kernel)

/-- The two sides in comparison 93. -/
@[expose]
noncomputable def panel92 : Group := groups4.getD 9 ([],[])

/-- Suggested receipts and ordered entries for comparison 93. -/
noncomputable def plan92 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 9 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts92_0 : Batch panel92 plan92.1 0 2 :=
  batch (by decide +kernel)

theorem paid92 : Paid panel92 plan92.1 := by
  exact paid receipts92_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section92_0 :
    Region panel92 plan92.1 0 1099511627775 6670 :=
  checked_empty (bank plan92 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut92 : Shut panel92 :=
  finish paid92 section92_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
