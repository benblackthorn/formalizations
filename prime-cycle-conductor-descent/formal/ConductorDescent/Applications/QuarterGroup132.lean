module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 133 through 135

The receipts for 14 parents give 45500 records in all.
The real comparison retains 6 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 133. -/
@[expose]
noncomputable def panel132 : Group := groups6.getD 14 ([],[])

/-- Suggested receipts and ordered entries for comparison 133. -/
noncomputable def plan132 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 14 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts132_0 : Batch panel132 plan132.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts132_2 : Batch panel132 plan132.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts132_4 : Batch panel132 plan132.1 4 6 :=
  batch (by decide +kernel)

theorem paid132 : Paid panel132 plan132.1 := by
  have v1 := receipts132_0.join receipts132_2
  have v2 := v1.join receipts132_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section132_0 :
    Region panel132 plan132.1 0 861494299526 15000 :=
  checked_empty (bank plan132 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section132_1 :
    Region panel132 plan132.1 861494299526 1099511627775 4263 :=
  checked_empty (bank plan132 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut132 : Shut panel132 := by
  have s1 := Scalar.Cover.join section132_0 section132_1 (by decide) (by decide)
  exact finish paid132 s1 (by decide +kernel)

/-- The two sides in comparison 134. -/
@[expose]
noncomputable def panel133 : Group := groups6.getD 15 ([],[])

/-- Suggested receipts and ordered entries for comparison 134. -/
noncomputable def plan133 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 15 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts133_0 : Batch panel133 plan133.1 0 2 :=
  batch (by decide +kernel)

theorem paid133 : Paid panel133 plan133.1 := by
  exact paid receipts133_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section133_0 :
    Region panel133 plan133.1 0 1099511627775 6385 :=
  checked_empty (bank plan133 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut133 : Shut panel133 :=
  finish paid133 section133_0 (by decide +kernel)

/-- The two sides in comparison 135. -/
@[expose]
noncomputable def panel134 : Group := groups6.getD 16 ([],[])

/-- Suggested receipts and ordered entries for comparison 135. -/
noncomputable def plan134 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 16 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts134_0 : Batch panel134 plan134.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts134_2 : Batch panel134 plan134.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts134_4 : Batch panel134 plan134.1 4 6 :=
  batch (by decide +kernel)

theorem paid134 : Paid panel134 plan134.1 := by
  have v1 := receipts134_0.join receipts134_2
  have v2 := v1.join receipts134_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section134_0 :
    Region panel134 plan134.1 0 829314923200 15000 :=
  checked_empty (bank plan134 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section134_1 :
    Region panel134 plan134.1 829314923200 1099511627775 4852 :=
  checked_empty (bank plan134 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut134 : Shut panel134 := by
  have s1 := Scalar.Cover.join section134_0 section134_1 (by decide) (by decide)
  exact finish paid134 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
