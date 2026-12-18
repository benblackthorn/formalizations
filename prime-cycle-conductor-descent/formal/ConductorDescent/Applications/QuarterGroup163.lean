module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange8

/-!
# Quarter comparisons 164 through 165

The receipts for 6 parents give 14408 records in all.
The real comparison retains 2 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 164. -/
@[expose]
noncomputable def panel163 : Group := groups8.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 164. -/
noncomputable def plan163 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups8).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts163_0 : Batch panel163 plan163.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts163_2 : Batch panel163 plan163.1 2 3 :=
  batch (by decide +kernel)

theorem paid163 : Paid panel163 plan163.1 := by
  have v1 := receipts163_0.join receipts163_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section163_0 :
    Region panel163 plan163.1 0 1099511627775 7197 :=
  checked_empty (bank plan163 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut163 : Shut panel163 :=
  finish paid163 section163_0 (by decide +kernel)

/-- The two sides in comparison 165. -/
@[expose]
noncomputable def panel164 : Group := groups8.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 165. -/
noncomputable def plan164 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups8).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts164_0 : Batch panel164 plan164.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts164_2 : Batch panel164 plan164.1 2 3 :=
  batch (by decide +kernel)

theorem paid164 : Paid panel164 plan164.1 := by
  have v1 := receipts164_0.join receipts164_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section164_0 :
    Region panel164 plan164.1 0 1099511627775 7211 :=
  checked_empty (bank plan164 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut164 : Shut panel164 :=
  finish paid164 section164_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
