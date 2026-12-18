module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Quarter comparisons 39 through 43

The receipts for 18 parents give 41941 records in all.
The real comparison retains 8 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 39. -/
@[expose]
noncomputable def panel38 : Group := groups1.getD 17 ([],[])

/-- Suggested receipts and ordered entries for comparison 39. -/
noncomputable def plan38 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 17 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts38_0 : Batch panel38 plan38.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts38_2 : Batch panel38 plan38.1 2 4 :=
  batch (by decide +kernel)

theorem paid38 : Paid panel38 plan38.1 := by
  have v1 := receipts38_0.join receipts38_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section38_0 :
    Region panel38 plan38.1 0 1099511627775 8623 :=
  checked_empty (bank plan38 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut38 : Shut panel38 :=
  finish paid38 section38_0 (by decide +kernel)

/-- The two sides in comparison 40. -/
@[expose]
noncomputable def panel39 : Group := groups1.getD 18 ([],[])

/-- Suggested receipts and ordered entries for comparison 40. -/
noncomputable def plan39 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 18 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts39_0 : Batch panel39 plan39.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts39_2 : Batch panel39 plan39.1 2 4 :=
  batch (by decide +kernel)

theorem paid39 : Paid panel39 plan39.1 := by
  have v1 := receipts39_0.join receipts39_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section39_0 :
    Region panel39 plan39.1 0 1099511627775 8674 :=
  checked_empty (bank plan39 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut39 : Shut panel39 :=
  finish paid39 section39_0 (by decide +kernel)

/-- The two sides in comparison 41. -/
@[expose]
noncomputable def panel40 : Group := groups1.getD 19 ([],[])

/-- Suggested receipts and ordered entries for comparison 41. -/
noncomputable def plan40 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 19 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts40_0 : Batch panel40 plan40.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts40_2 : Batch panel40 plan40.1 2 4 :=
  batch (by decide +kernel)

theorem paid40 : Paid panel40 plan40.1 := by
  have v1 := receipts40_0.join receipts40_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section40_0 :
    Region panel40 plan40.1 0 1099511627775 8453 :=
  checked_empty (bank plan40 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut40 : Shut panel40 :=
  finish paid40 section40_0 (by decide +kernel)

/-- The two sides in comparison 42. -/
@[expose]
noncomputable def panel41 : Group := groups1.getD 20 ([],[])

/-- Suggested receipts and ordered entries for comparison 42. -/
noncomputable def plan41 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 20 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts41_0 : Batch panel41 plan41.1 0 2 :=
  batch (by decide +kernel)

theorem paid41 : Paid panel41 plan41.1 := by
  exact paid receipts41_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section41_0 :
    Region panel41 plan41.1 0 1099511627775 7702 :=
  checked_empty (bank plan41 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut41 : Shut panel41 :=
  finish paid41 section41_0 (by decide +kernel)

/-- The two sides in comparison 43. -/
@[expose]
noncomputable def panel42 : Group := groups1.getD 21 ([],[])

/-- Suggested receipts and ordered entries for comparison 43. -/
noncomputable def plan42 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 21 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts42_0 : Batch panel42 plan42.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts42_2 : Batch panel42 plan42.1 2 4 :=
  batch (by decide +kernel)

theorem paid42 : Paid panel42 plan42.1 := by
  have v1 := receipts42_0.join receipts42_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section42_0 :
    Region panel42 plan42.1 0 1099511627775 8489 :=
  checked_empty (bank plan42 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut42 : Shut panel42 :=
  finish paid42 section42_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
