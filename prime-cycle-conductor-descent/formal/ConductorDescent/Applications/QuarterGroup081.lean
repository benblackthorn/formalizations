module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 82 through 83

The receipts for 12 parents give 39573 records in all.
The real comparison retains 12 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 82. -/
@[expose]
noncomputable def panel81 : Group := groups3.getD 18 ([],[])

/-- Suggested receipts and ordered entries for comparison 82. -/
noncomputable def plan81 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 18 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts81_0 : Batch panel81 plan81.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts81_2 : Batch panel81 plan81.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts81_4 : Batch panel81 plan81.1 4 6 :=
  batch (by decide +kernel)

theorem paid81 : Paid panel81 plan81.1 := by
  have v1 := receipts81_0.join receipts81_2
  have v2 := v1.join receipts81_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section81_0 :
    Region panel81 plan81.1 0 836614139816 15000 :=
  checked_empty (bank plan81 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section81_1 :
    Region panel81 plan81.1 836614139816 1099511627775 4543 :=
  checked_empty (bank plan81 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut81 : Shut panel81 := by
  have s1 := Scalar.Cover.join section81_0 section81_1 (by decide) (by decide)
  exact finish paid81 s1 (by decide +kernel)

/-- The two sides in comparison 83. -/
@[expose]
noncomputable def panel82 : Group := groups3.getD 19 ([],[])

/-- Suggested receipts and ordered entries for comparison 83. -/
noncomputable def plan82 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 19 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts82_0 : Batch panel82 plan82.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts82_2 : Batch panel82 plan82.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts82_4 : Batch panel82 plan82.1 4 6 :=
  batch (by decide +kernel)

theorem paid82 : Paid panel82 plan82.1 := by
  have v1 := receipts82_0.join receipts82_2
  have v2 := v1.join receipts82_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section82_0 :
    Region panel82 plan82.1 0 817196629662 15000 :=
  checked_empty (bank plan82 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section82_1 :
    Region panel82 plan82.1 817196629662 1099511627775 5030 :=
  checked_empty (bank plan82 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut82 : Shut panel82 := by
  have s1 := Scalar.Cover.join section82_0 section82_1 (by decide) (by decide)
  exact finish paid82 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
