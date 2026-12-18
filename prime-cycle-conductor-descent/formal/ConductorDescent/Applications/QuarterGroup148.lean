module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 149 through 150

The receipts for 12 parents give 38050 records in all.
The real comparison retains 4 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 149. -/
@[expose]
noncomputable def panel148 : Group := groups6.getD 30 ([],[])

/-- Suggested receipts and ordered entries for comparison 149. -/
noncomputable def plan148 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 30 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts148_0 : Batch panel148 plan148.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts148_2 : Batch panel148 plan148.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts148_4 : Batch panel148 plan148.1 4 6 :=
  batch (by decide +kernel)

theorem paid148 : Paid panel148 plan148.1 := by
  have v1 := receipts148_0.join receipts148_2
  have v2 := v1.join receipts148_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section148_0 :
    Region panel148 plan148.1 0 879279449274 15000 :=
  checked_empty (bank plan148 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section148_1 :
    Region panel148 plan148.1 879279449274 1099511627775 3884 :=
  checked_empty (bank plan148 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut148 : Shut panel148 := by
  have s1 := Scalar.Cover.join section148_0 section148_1 (by decide) (by decide)
  exact finish paid148 s1 (by decide +kernel)

/-- The two sides in comparison 150. -/
@[expose]
noncomputable def panel149 : Group := groups6.getD 31 ([],[])

/-- Suggested receipts and ordered entries for comparison 150. -/
noncomputable def plan149 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 31 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts149_0 : Batch panel149 plan149.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts149_2 : Batch panel149 plan149.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts149_4 : Batch panel149 plan149.1 4 6 :=
  batch (by decide +kernel)

theorem paid149 : Paid panel149 plan149.1 := by
  have v1 := receipts149_0.join receipts149_2
  have v2 := v1.join receipts149_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section149_0 :
    Region panel149 plan149.1 0 858375923204 14999 :=
  checked_empty (bank plan149 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section149_1 :
    Region panel149 plan149.1 858375923204 1099511627775 4167 :=
  checked_empty (bank plan149 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut149 : Shut panel149 := by
  have s1 := Scalar.Cover.join section149_0 section149_1 (by decide) (by decide)
  exact finish paid149 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
