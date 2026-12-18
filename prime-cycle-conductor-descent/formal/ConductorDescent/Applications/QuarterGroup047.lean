module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 48 through 55

The receipts for 26 parents give 43445 records in all.
The real comparison retains 9 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 48. -/
@[expose]
noncomputable def panel47 : Group := groups2.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 48. -/
noncomputable def plan47 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts47_0 : Batch panel47 plan47.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts47_2 : Batch panel47 plan47.1 2 4 :=
  batch (by decide +kernel)

theorem paid47 : Paid panel47 plan47.1 := by
  have v1 := receipts47_0.join receipts47_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section47_0 :
    Region panel47 plan47.1 0 1099511627775 4552 :=
  checked_empty (bank plan47 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut47 : Shut panel47 :=
  finish paid47 section47_0 (by decide +kernel)

/-- The two sides in comparison 49. -/
@[expose]
noncomputable def panel48 : Group := groups2.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 49. -/
noncomputable def plan48 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts48_0 : Batch panel48 plan48.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts48_2 : Batch panel48 plan48.1 2 4 :=
  batch (by decide +kernel)

theorem paid48 : Paid panel48 plan48.1 := by
  have v1 := receipts48_0.join receipts48_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section48_0 :
    Region panel48 plan48.1 0 1099511627775 4654 :=
  checked_empty (bank plan48 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut48 : Shut panel48 :=
  finish paid48 section48_0 (by decide +kernel)

/-- The two sides in comparison 50. -/
@[expose]
noncomputable def panel49 : Group := groups2.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 50. -/
noncomputable def plan49 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts49_0 : Batch panel49 plan49.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts49_2 : Batch panel49 plan49.1 2 4 :=
  batch (by decide +kernel)

theorem paid49 : Paid panel49 plan49.1 := by
  have v1 := receipts49_0.join receipts49_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section49_0 :
    Region panel49 plan49.1 0 1099511627775 4571 :=
  checked_empty (bank plan49 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut49 : Shut panel49 :=
  finish paid49 section49_0 (by decide +kernel)

/-- The two sides in comparison 51. -/
@[expose]
noncomputable def panel50 : Group := groups2.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 51. -/
noncomputable def plan50 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts50_0 : Batch panel50 plan50.1 0 2 :=
  batch (by decide +kernel)

theorem paid50 : Paid panel50 plan50.1 := by
  exact paid receipts50_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section50_0 :
    Region panel50 plan50.1 0 1099511627775 5854 :=
  checked_empty (bank plan50 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut50 : Shut panel50 :=
  finish paid50 section50_0 (by decide +kernel)

/-- The two sides in comparison 52. -/
@[expose]
noncomputable def panel51 : Group := groups2.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 52. -/
noncomputable def plan51 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts51_0 : Batch panel51 plan51.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts51_2 : Batch panel51 plan51.1 2 4 :=
  batch (by decide +kernel)

theorem paid51 : Paid panel51 plan51.1 := by
  have v1 := receipts51_0.join receipts51_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section51_0 :
    Region panel51 plan51.1 0 1099511627775 4515 :=
  checked_empty (bank plan51 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut51 : Shut panel51 :=
  finish paid51 section51_0 (by decide +kernel)

/-- The two sides in comparison 53. -/
@[expose]
noncomputable def panel52 : Group := groups2.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 53. -/
noncomputable def plan52 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts52_0 : Batch panel52 plan52.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts52_2 : Batch panel52 plan52.1 2 4 :=
  batch (by decide +kernel)

theorem paid52 : Paid panel52 plan52.1 := by
  have v1 := receipts52_0.join receipts52_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section52_0 :
    Region panel52 plan52.1 0 1099511627775 4592 :=
  checked_empty (bank plan52 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut52 : Shut panel52 :=
  finish paid52 section52_0 (by decide +kernel)

/-- The two sides in comparison 54. -/
@[expose]
noncomputable def panel53 : Group := groups2.getD 6 ([],[])

/-- Suggested receipts and ordered entries for comparison 54. -/
noncomputable def plan53 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 6 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts53_0 : Batch panel53 plan53.1 0 2 :=
  batch (by decide +kernel)

theorem paid53 : Paid panel53 plan53.1 := by
  exact paid receipts53_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section53_0 :
    Region panel53 plan53.1 0 1099511627775 7013 :=
  checked_empty (bank plan53 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut53 : Shut panel53 :=
  finish paid53 section53_0 (by decide +kernel)

/-- The two sides in comparison 55. -/
@[expose]
noncomputable def panel54 : Group := groups2.getD 7 ([],[])

/-- Suggested receipts and ordered entries for comparison 55. -/
noncomputable def plan54 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 7 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts54_0 : Batch panel54 plan54.1 0 2 :=
  batch (by decide +kernel)

theorem paid54 : Paid panel54 plan54.1 := by
  exact paid receipts54_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section54_0 :
    Region panel54 plan54.1 0 1099511627775 7694 :=
  checked_empty (bank plan54 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut54 : Shut panel54 :=
  finish paid54 section54_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
