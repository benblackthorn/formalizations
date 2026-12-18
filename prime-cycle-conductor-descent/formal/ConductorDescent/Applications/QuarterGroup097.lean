module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Quarter comparisons 98 through 102

The receipts for 14 parents give 44895 records in all.
The real comparison retains 32 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 98. -/
@[expose]
noncomputable def panel97 : Group := groups5.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 98. -/
noncomputable def plan97 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts97_0 : Batch panel97 plan97.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts97_2 : Batch panel97 plan97.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts97_4 : Batch panel97 plan97.1 4 6 :=
  batch (by decide +kernel)

theorem paid97 : Paid panel97 plan97.1 := by
  have v1 := receipts97_0.join receipts97_2
  have v2 := v1.join receipts97_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section97_0 :
    Region panel97 plan97.1 0 1099511627775 13961 :=
  checked_empty (bank plan97 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut97 : Shut panel97 :=
  finish paid97 section97_0 (by decide +kernel)

/-- The two sides in comparison 99. -/
@[expose]
noncomputable def panel98 : Group := groups5.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 99. -/
noncomputable def plan98 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts98_0 : Batch panel98 plan98.1 0 2 :=
  batch (by decide +kernel)

theorem paid98 : Paid panel98 plan98.1 := by
  exact paid receipts98_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section98_0 :
    Region panel98 plan98.1 0 1099511627775 8415 :=
  checked_empty (bank plan98 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut98 : Shut panel98 :=
  finish paid98 section98_0 (by decide +kernel)

/-- The two sides in comparison 100. -/
@[expose]
noncomputable def panel99 : Group := groups5.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 100. -/
noncomputable def plan99 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts99_0 : Batch panel99 plan99.1 0 2 :=
  batch (by decide +kernel)

theorem paid99 : Paid panel99 plan99.1 := by
  exact paid receipts99_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section99_0 :
    Region panel99 plan99.1 0 1099511627775 7518 :=
  checked_empty (bank plan99 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut99 : Shut panel99 :=
  finish paid99 section99_0 (by decide +kernel)

/-- The two sides in comparison 101. -/
@[expose]
noncomputable def panel100 : Group := groups5.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 101. -/
noncomputable def plan100 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts100_0 : Batch panel100 plan100.1 0 2 :=
  batch (by decide +kernel)

theorem paid100 : Paid panel100 plan100.1 := by
  exact paid receipts100_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section100_0 :
    Region panel100 plan100.1 0 1099511627775 7549 :=
  checked_empty (bank plan100 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut100 : Shut panel100 :=
  finish paid100 section100_0 (by decide +kernel)

/-- The two sides in comparison 102. -/
@[expose]
noncomputable def panel101 : Group := groups5.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 102. -/
noncomputable def plan101 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts101_0 : Batch panel101 plan101.1 0 2 :=
  batch (by decide +kernel)

theorem paid101 : Paid panel101 plan101.1 := by
  exact paid receipts101_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section101_0 :
    Region panel101 plan101.1 0 1099511627775 7452 :=
  checked_empty (bank plan101 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut101 : Shut panel101 :=
  finish paid101 section101_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
