module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 153 through 154

The receipts for 12 parents give 38526 records in all.
The real comparison retains 4 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 153. -/
@[expose]
noncomputable def panel152 : Group := groups6.getD 34 ([],[])

/-- Suggested receipts and ordered entries for comparison 153. -/
noncomputable def plan152 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 34 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts152_0 : Batch panel152 plan152.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts152_2 : Batch panel152 plan152.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts152_4 : Batch panel152 plan152.1 4 6 :=
  batch (by decide +kernel)

theorem paid152 : Paid panel152 plan152.1 := by
  have v1 := receipts152_0.join receipts152_2
  have v2 := v1.join receipts152_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section152_0 :
    Region panel152 plan152.1 0 847341874070 15000 :=
  checked_empty (bank plan152 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section152_1 :
    Region panel152 plan152.1 847341874070 1099511627775 4481 :=
  checked_empty (bank plan152 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut152 : Shut panel152 := by
  have s1 := Scalar.Cover.join section152_0 section152_1 (by decide) (by decide)
  exact finish paid152 s1 (by decide +kernel)

/-- The two sides in comparison 154. -/
@[expose]
noncomputable def panel153 : Group := groups6.getD 35 ([],[])

/-- Suggested receipts and ordered entries for comparison 154. -/
noncomputable def plan153 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 35 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts153_0 : Batch panel153 plan153.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts153_2 : Batch panel153 plan153.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts153_4 : Batch panel153 plan153.1 4 6 :=
  batch (by decide +kernel)

theorem paid153 : Paid panel153 plan153.1 := by
  have v1 := receipts153_0.join receipts153_2
  have v2 := v1.join receipts153_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section153_0 :
    Region panel153 plan153.1 0 861909225814 15000 :=
  checked_empty (bank plan153 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section153_1 :
    Region panel153 plan153.1 861909225814 1099511627775 4045 :=
  checked_empty (bank plan153 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut153 : Shut panel153 := by
  have s1 := Scalar.Cover.join section153_0 section153_1 (by decide) (by decide)
  exact finish paid153 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
