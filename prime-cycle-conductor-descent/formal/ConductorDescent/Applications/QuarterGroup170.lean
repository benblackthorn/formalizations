module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange8

/-!
# Quarter comparison 171

The receipts for 5 parents give 19623 records in all.
The real comparison retains 2 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 171. -/
@[expose]
noncomputable def panel170 : Group := groups9.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 171. -/
noncomputable def plan170 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups9).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts170_0 : Batch panel170 plan170.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts170_2 : Batch panel170 plan170.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts170_4 : Batch panel170 plan170.1 4 5 :=
  batch (by decide +kernel)

theorem paid170 : Paid panel170 plan170.1 := by
  have v1 := receipts170_0.join receipts170_2
  have v2 := v1.join receipts170_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section170_0 :
    Region panel170 plan170.1 0 833876001304 15000 :=
  checked_empty (bank plan170 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section170_1 :
    Region panel170 plan170.1 833876001304 1099511627775 4623 :=
  checked_empty (bank plan170 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut170 : Shut panel170 := by
  have s1 := Scalar.Cover.join section170_0 section170_1 (by decide) (by decide)
  exact finish paid170 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
