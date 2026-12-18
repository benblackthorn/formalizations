module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 122 through 123

The receipts for 12 parents give 36764 records in all.
The real comparison retains 6 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 122. -/
@[expose]
noncomputable def panel121 : Group := groups6.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 122. -/
noncomputable def plan121 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts121_0 : Batch panel121 plan121.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts121_2 : Batch panel121 plan121.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts121_4 : Batch panel121 plan121.1 4 6 :=
  batch (by decide +kernel)

theorem paid121 : Paid panel121 plan121.1 := by
  have v1 := receipts121_0.join receipts121_2
  have v2 := v1.join receipts121_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section121_0 :
    Region panel121 plan121.1 0 929862409618 15000 :=
  checked_empty (bank plan121 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section121_1 :
    Region panel121 plan121.1 929862409618 1099511627775 2751 :=
  checked_empty (bank plan121 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut121 : Shut panel121 := by
  have s1 := Scalar.Cover.join section121_0 section121_1 (by decide) (by decide)
  exact finish paid121 s1 (by decide +kernel)

/-- The two sides in comparison 123. -/
@[expose]
noncomputable def panel122 : Group := groups6.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 123. -/
noncomputable def plan122 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts122_0 : Batch panel122 plan122.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts122_2 : Batch panel122 plan122.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts122_4 : Batch panel122 plan122.1 4 6 :=
  batch (by decide +kernel)

theorem paid122 : Paid panel122 plan122.1 := by
  have v1 := receipts122_0.join receipts122_2
  have v2 := v1.join receipts122_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section122_0 :
    Region panel122 plan122.1 0 865050232644 15000 :=
  checked_empty (bank plan122 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section122_1 :
    Region panel122 plan122.1 865050232644 1099511627775 4013 :=
  checked_empty (bank plan122 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut122 : Shut panel122 := by
  have s1 := Scalar.Cover.join section122_0 section122_1 (by decide) (by decide)
  exact finish paid122 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
