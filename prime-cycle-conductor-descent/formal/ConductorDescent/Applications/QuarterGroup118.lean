module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 119 through 121

The receipts for 15 parents give 47314 records in all.
The real comparison retains 8 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 119. -/
@[expose]
noncomputable def panel118 : Group := groups6.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 119. -/
noncomputable def plan118 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts118_0 : Batch panel118 plan118.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts118_2 : Batch panel118 plan118.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts118_4 : Batch panel118 plan118.1 4 6 :=
  batch (by decide +kernel)

theorem paid118 : Paid panel118 plan118.1 := by
  have v1 := receipts118_0.join receipts118_2
  have v2 := v1.join receipts118_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section118_0 :
    Region panel118 plan118.1 0 860905757648 15000 :=
  checked_empty (bank plan118 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section118_1 :
    Region panel118 plan118.1 860905757648 1099511627775 4309 :=
  checked_empty (bank plan118 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut118 : Shut panel118 := by
  have s1 := Scalar.Cover.join section118_0 section118_1 (by decide) (by decide)
  exact finish paid118 s1 (by decide +kernel)

/-- The two sides in comparison 120. -/
@[expose]
noncomputable def panel119 : Group := groups6.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 120. -/
noncomputable def plan119 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts119_0 : Batch panel119 plan119.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts119_2 : Batch panel119 plan119.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts119_4 : Batch panel119 plan119.1 4 6 :=
  batch (by decide +kernel)

theorem paid119 : Paid panel119 plan119.1 := by
  have v1 := receipts119_0.join receipts119_2
  have v2 := v1.join receipts119_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section119_0 :
    Region panel119 plan119.1 0 856543301148 14997 :=
  checked_empty (bank plan119 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section119_1 :
    Region panel119 plan119.1 856543301148 1099511627775 4348 :=
  checked_empty (bank plan119 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut119 : Shut panel119 := by
  have s1 := Scalar.Cover.join section119_0 section119_1 (by decide) (by decide)
  exact finish paid119 s1 (by decide +kernel)

/-- The two sides in comparison 121. -/
@[expose]
noncomputable def panel120 : Group := groups6.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 121. -/
noncomputable def plan120 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts120_0 : Batch panel120 plan120.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts120_2 : Batch panel120 plan120.1 2 3 :=
  batch (by decide +kernel)

theorem paid120 : Paid panel120 plan120.1 := by
  have v1 := receipts120_0.join receipts120_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section120_0 :
    Region panel120 plan120.1 0 1099511627775 8660 :=
  checked_empty (bank plan120 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut120 : Shut panel120 :=
  finish paid120 section120_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
