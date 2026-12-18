module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 124 through 126

The receipts for 10 parents give 34879 records in all.
The real comparison retains 2 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 124. -/
@[expose]
noncomputable def panel123 : Group := groups6.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 124. -/
noncomputable def plan123 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts123_0 : Batch panel123 plan123.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts123_2 : Batch panel123 plan123.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts123_4 : Batch panel123 plan123.1 4 6 :=
  batch (by decide +kernel)

theorem paid123 : Paid panel123 plan123.1 := by
  have v1 := receipts123_0.join receipts123_2
  have v2 := v1.join receipts123_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section123_0 :
    Region panel123 plan123.1 0 854715638570 15000 :=
  checked_empty (bank plan123 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section123_1 :
    Region panel123 plan123.1 854715638570 1099511627775 4337 :=
  checked_empty (bank plan123 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut123 : Shut panel123 := by
  have s1 := Scalar.Cover.join section123_0 section123_1 (by decide) (by decide)
  exact finish paid123 s1 (by decide +kernel)

/-- The two sides in comparison 125. -/
@[expose]
noncomputable def panel124 : Group := groups6.getD 6 ([],[])

/-- Suggested receipts and ordered entries for comparison 125. -/
noncomputable def plan124 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 6 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts124_0 : Batch panel124 plan124.1 0 2 :=
  batch (by decide +kernel)

theorem paid124 : Paid panel124 plan124.1 := by
  exact paid receipts124_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section124_0 :
    Region panel124 plan124.1 0 1099511627775 7739 :=
  checked_empty (bank plan124 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut124 : Shut panel124 :=
  finish paid124 section124_0 (by decide +kernel)

/-- The two sides in comparison 126. -/
@[expose]
noncomputable def panel125 : Group := groups6.getD 7 ([],[])

/-- Suggested receipts and ordered entries for comparison 126. -/
noncomputable def plan125 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 7 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts125_0 : Batch panel125 plan125.1 0 2 :=
  batch (by decide +kernel)

theorem paid125 : Paid panel125 plan125.1 := by
  exact paid receipts125_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section125_0 :
    Region panel125 plan125.1 0 1099511627775 7803 :=
  checked_empty (bank plan125 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut125 : Shut panel125 :=
  finish paid125 section125_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
