module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 141 through 144

The receipts for 12 parents give 38926 records in all.
The real comparison retains 10 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 141. -/
@[expose]
noncomputable def panel140 : Group := groups6.getD 22 ([],[])

/-- Suggested receipts and ordered entries for comparison 141. -/
noncomputable def plan140 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 22 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts140_0 : Batch panel140 plan140.1 0 2 :=
  batch (by decide +kernel)

theorem paid140 : Paid panel140 plan140.1 := by
  exact paid receipts140_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section140_0 :
    Region panel140 plan140.1 0 1099511627775 6474 :=
  checked_empty (bank plan140 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut140 : Shut panel140 :=
  finish paid140 section140_0 (by decide +kernel)

/-- The two sides in comparison 142. -/
@[expose]
noncomputable def panel141 : Group := groups6.getD 23 ([],[])

/-- Suggested receipts and ordered entries for comparison 142. -/
noncomputable def plan141 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 23 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts141_0 : Batch panel141 plan141.1 0 2 :=
  batch (by decide +kernel)

theorem paid141 : Paid panel141 plan141.1 := by
  exact paid receipts141_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section141_0 :
    Region panel141 plan141.1 0 1099511627775 5818 :=
  checked_empty (bank plan141 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut141 : Shut panel141 :=
  finish paid141 section141_0 (by decide +kernel)

/-- The two sides in comparison 143. -/
@[expose]
noncomputable def panel142 : Group := groups6.getD 24 ([],[])

/-- Suggested receipts and ordered entries for comparison 143. -/
noncomputable def plan142 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 24 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts142_0 : Batch panel142 plan142.1 0 2 :=
  batch (by decide +kernel)

theorem paid142 : Paid panel142 plan142.1 := by
  exact paid receipts142_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section142_0 :
    Region panel142 plan142.1 0 1099511627775 7231 :=
  checked_empty (bank plan142 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut142 : Shut panel142 :=
  finish paid142 section142_0 (by decide +kernel)

/-- The two sides in comparison 144. -/
@[expose]
noncomputable def panel143 : Group := groups6.getD 25 ([],[])

/-- Suggested receipts and ordered entries for comparison 144. -/
noncomputable def plan143 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 25 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts143_0 : Batch panel143 plan143.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts143_2 : Batch panel143 plan143.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts143_4 : Batch panel143 plan143.1 4 6 :=
  batch (by decide +kernel)

theorem paid143 : Paid panel143 plan143.1 := by
  have v1 := receipts143_0.join receipts143_2
  have v2 := v1.join receipts143_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section143_0 :
    Region panel143 plan143.1 0 849869062878 15000 :=
  checked_empty (bank plan143 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section143_1 :
    Region panel143 plan143.1 849869062878 1099511627775 4403 :=
  checked_empty (bank plan143 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut143 : Shut panel143 := by
  have s1 := Scalar.Cover.join section143_0 section143_1 (by decide) (by decide)
  exact finish paid143 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
