module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Quarter comparisons 84 through 86

The receipts for 14 parents give 46992 records in all.
The real comparison retains 8 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 84. -/
@[expose]
noncomputable def panel83 : Group := groups4.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 84. -/
noncomputable def plan83 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts83_0 : Batch panel83 plan83.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts83_2 : Batch panel83 plan83.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts83_4 : Batch panel83 plan83.1 4 6 :=
  batch (by decide +kernel)

theorem paid83 : Paid panel83 plan83.1 := by
  have v1 := receipts83_0.join receipts83_2
  have v2 := v1.join receipts83_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section83_0 :
    Region panel83 plan83.1 0 792256045648 15000 :=
  checked_empty (bank plan83 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section83_1 :
    Region panel83 plan83.1 792256045648 1099511627775 5784 :=
  checked_empty (bank plan83 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut83 : Shut panel83 := by
  have s1 := Scalar.Cover.join section83_0 section83_1 (by decide) (by decide)
  exact finish paid83 s1 (by decide +kernel)

/-- The two sides in comparison 85. -/
@[expose]
noncomputable def panel84 : Group := groups4.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 85. -/
noncomputable def plan84 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts84_0 : Batch panel84 plan84.1 0 2 :=
  batch (by decide +kernel)

theorem paid84 : Paid panel84 plan84.1 := by
  exact paid receipts84_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section84_0 :
    Region panel84 plan84.1 0 1099511627775 6446 :=
  checked_empty (bank plan84 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut84 : Shut panel84 :=
  finish paid84 section84_0 (by decide +kernel)

/-- The two sides in comparison 86. -/
@[expose]
noncomputable def panel85 : Group := groups4.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 86. -/
noncomputable def plan85 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts85_0 : Batch panel85 plan85.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts85_2 : Batch panel85 plan85.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts85_4 : Batch panel85 plan85.1 4 6 :=
  batch (by decide +kernel)

theorem paid85 : Paid panel85 plan85.1 := by
  have v1 := receipts85_0.join receipts85_2
  have v2 := v1.join receipts85_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section85_0 :
    Region panel85 plan85.1 0 838601920744 15000 :=
  checked_empty (bank plan85 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section85_1 :
    Region panel85 plan85.1 838601920744 1099511627775 4762 :=
  checked_empty (bank plan85 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut85 : Shut panel85 := by
  have s1 := Scalar.Cover.join section85_0 section85_1 (by decide) (by decide)
  exact finish paid85 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
