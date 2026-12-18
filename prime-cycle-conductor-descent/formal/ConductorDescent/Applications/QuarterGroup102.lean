module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Quarter comparison 103

The receipts for 2 parents give 8416 records in all.
The real comparison retains 0 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 103. -/
@[expose]
noncomputable def panel102 : Group := groups5.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 103. -/
noncomputable def plan102 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts102_0 : Batch panel102 plan102.1 0 2 :=
  batch (by decide +kernel)

theorem paid102 : Paid panel102 plan102.1 := by
  exact paid receipts102_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section102_0 :
    Region panel102 plan102.1 0 1099511627775 8416 :=
  checked_empty (bank plan102 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut102 : Shut panel102 :=
  finish paid102 section102_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
