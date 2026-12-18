module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 151 through 152

The receipts for 12 parents give 38980 records in all.
The real comparison retains 4 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 151. -/
@[expose]
noncomputable def panel150 : Group := groups6.getD 32 ([],[])

/-- Suggested receipts and ordered entries for comparison 151. -/
noncomputable def plan150 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 32 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts150_0 : Batch panel150 plan150.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts150_2 : Batch panel150 plan150.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts150_4 : Batch panel150 plan150.1 4 6 :=
  batch (by decide +kernel)

theorem paid150 : Paid panel150 plan150.1 := by
  have v1 := receipts150_0.join receipts150_2
  have v2 := v1.join receipts150_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section150_0 :
    Region panel150 plan150.1 0 852461372200 15000 :=
  checked_empty (bank plan150 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section150_1 :
    Region panel150 plan150.1 852461372200 1099511627775 4400 :=
  checked_empty (bank plan150 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut150 : Shut panel150 := by
  have s1 := Scalar.Cover.join section150_0 section150_1 (by decide) (by decide)
  exact finish paid150 s1 (by decide +kernel)

/-- The two sides in comparison 152. -/
@[expose]
noncomputable def panel151 : Group := groups6.getD 33 ([],[])

/-- Suggested receipts and ordered entries for comparison 152. -/
noncomputable def plan151 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 33 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts151_0 : Batch panel151 plan151.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts151_2 : Batch panel151 plan151.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts151_4 : Batch panel151 plan151.1 4 6 :=
  batch (by decide +kernel)

theorem paid151 : Paid panel151 plan151.1 := by
  have v1 := receipts151_0.join receipts151_2
  have v2 := v1.join receipts151_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section151_0 :
    Region panel151 plan151.1 0 842432124428 15000 :=
  checked_empty (bank plan151 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section151_1 :
    Region panel151 plan151.1 842432124428 1099511627775 4580 :=
  checked_empty (bank plan151 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut151 : Shut panel151 := by
  have s1 := Scalar.Cover.join section151_0 section151_1 (by decide) (by decide)
  exact finish paid151 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
