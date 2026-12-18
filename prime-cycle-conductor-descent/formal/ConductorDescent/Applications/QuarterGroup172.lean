module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange10

/-!
# Quarter comparisons 173 through 174

The receipts for 12 parents give 42471 records in all.
The real comparison retains 6 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 173. -/
@[expose]
noncomputable def panel172 : Group := groups10.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 173. -/
noncomputable def plan172 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups10).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts172_0 : Batch panel172 plan172.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts172_2 : Batch panel172 plan172.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts172_4 : Batch panel172 plan172.1 4 6 :=
  batch (by decide +kernel)

theorem paid172 : Paid panel172 plan172.1 := by
  have v1 := receipts172_0.join receipts172_2
  have v2 := v1.join receipts172_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section172_0 :
    Region panel172 plan172.1 0 781025264016 14998 :=
  checked_empty (bank plan172 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section172_1 :
    Region panel172 plan172.1 781025264016 1099511627775 6203 :=
  checked_empty (bank plan172 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut172 : Shut panel172 := by
  have s1 := Scalar.Cover.join section172_0 section172_1 (by decide) (by decide)
  exact finish paid172 s1 (by decide +kernel)

/-- The two sides in comparison 174. -/
@[expose]
noncomputable def panel173 : Group := groups10.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 174. -/
noncomputable def plan173 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups10).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts173_0 : Batch panel173 plan173.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts173_2 : Batch panel173 plan173.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts173_4 : Batch panel173 plan173.1 4 6 :=
  batch (by decide +kernel)

theorem paid173 : Paid panel173 plan173.1 := by
  have v1 := receipts173_0.join receipts173_2
  have v2 := v1.join receipts173_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section173_0 :
    Region panel173 plan173.1 0 770938996640 15000 :=
  checked_empty (bank plan173 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section173_1 :
    Region panel173 plan173.1 770938996640 1099511627775 6270 :=
  checked_empty (bank plan173 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut173 : Shut panel173 := by
  have s1 := Scalar.Cover.join section173_0 section173_1 (by decide) (by decide)
  exact finish paid173 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
