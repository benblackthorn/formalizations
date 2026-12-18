module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparison 163

The receipts for 3 parents give 7296 records in all.
The real comparison retains 0 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 163. -/
@[expose]
noncomputable def panel162 : Group := groups7.getD 8 ([],[])

/-- Suggested receipts and ordered entries for comparison 163. -/
noncomputable def plan162 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 8 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts162_0 : Batch panel162 plan162.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts162_2 : Batch panel162 plan162.1 2 3 :=
  batch (by decide +kernel)

theorem paid162 : Paid panel162 plan162.1 := by
  have v1 := receipts162_0.join receipts162_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section162_0 :
    Region panel162 plan162.1 0 1099511627775 7296 :=
  checked_empty (bank plan162 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut162 : Shut panel162 :=
  finish paid162 section162_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
