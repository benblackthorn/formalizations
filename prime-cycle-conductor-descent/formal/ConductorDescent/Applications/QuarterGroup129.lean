module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 130 through 132

The receipts for 14 parents give 44906 records in all.
The real comparison retains 12 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 130. -/
@[expose]
noncomputable def panel129 : Group := groups6.getD 11 ([],[])

/-- Suggested receipts and ordered entries for comparison 130. -/
noncomputable def plan129 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 11 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts129_0 : Batch panel129 plan129.1 0 2 :=
  batch (by decide +kernel)

theorem paid129 : Paid panel129 plan129.1 := by
  exact paid receipts129_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section129_0 :
    Region panel129 plan129.1 0 1099511627775 6483 :=
  checked_empty (bank plan129 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut129 : Shut panel129 :=
  finish paid129 section129_0 (by decide +kernel)

/-- The two sides in comparison 131. -/
@[expose]
noncomputable def panel130 : Group := groups6.getD 12 ([],[])

/-- Suggested receipts and ordered entries for comparison 131. -/
noncomputable def plan130 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 12 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts130_0 : Batch panel130 plan130.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts130_2 : Batch panel130 plan130.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts130_4 : Batch panel130 plan130.1 4 6 :=
  batch (by decide +kernel)

theorem paid130 : Paid panel130 plan130.1 := by
  have v1 := receipts130_0.join receipts130_2
  have v2 := v1.join receipts130_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section130_0 :
    Region panel130 plan130.1 0 852536593974 14998 :=
  checked_empty (bank plan130 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section130_1 :
    Region panel130 plan130.1 852536593974 1099511627775 4220 :=
  checked_empty (bank plan130 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut130 : Shut panel130 := by
  have s1 := Scalar.Cover.join section130_0 section130_1 (by decide) (by decide)
  exact finish paid130 s1 (by decide +kernel)

/-- The two sides in comparison 132. -/
@[expose]
noncomputable def panel131 : Group := groups6.getD 13 ([],[])

/-- Suggested receipts and ordered entries for comparison 132. -/
noncomputable def plan131 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 13 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts131_0 : Batch panel131 plan131.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts131_2 : Batch panel131 plan131.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts131_4 : Batch panel131 plan131.1 4 6 :=
  batch (by decide +kernel)

theorem paid131 : Paid panel131 plan131.1 := by
  have v1 := receipts131_0.join receipts131_2
  have v2 := v1.join receipts131_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section131_0 :
    Region panel131 plan131.1 0 862733841180 15000 :=
  checked_empty (bank plan131 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section131_1 :
    Region panel131 plan131.1 862733841180 1099511627775 4205 :=
  checked_empty (bank plan131 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut131 : Shut panel131 := by
  have s1 := Scalar.Cover.join section131_0 section131_1 (by decide) (by decide)
  exact finish paid131 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
