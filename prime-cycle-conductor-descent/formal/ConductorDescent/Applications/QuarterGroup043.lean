module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Quarter comparisons 44 through 47

The receipts for 16 parents give 22088 records in all.
The real comparison retains 4 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 44. -/
@[expose]
noncomputable def panel43 : Group := groups1.getD 22 ([],[])

/-- Suggested receipts and ordered entries for comparison 44. -/
noncomputable def plan43 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 22 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts43_0 : Batch panel43 plan43.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts43_2 : Batch panel43 plan43.1 2 4 :=
  batch (by decide +kernel)

theorem paid43 : Paid panel43 plan43.1 := by
  have v1 := receipts43_0.join receipts43_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section43_0 :
    Region panel43 plan43.1 0 1099511627775 8390 :=
  checked_empty (bank plan43 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut43 : Shut panel43 :=
  finish paid43 section43_0 (by decide +kernel)

/-- The two sides in comparison 45. -/
@[expose]
noncomputable def panel44 : Group := groups1.getD 23 ([],[])

/-- Suggested receipts and ordered entries for comparison 45. -/
noncomputable def plan44 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 23 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts44_0 : Batch panel44 plan44.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts44_2 : Batch panel44 plan44.1 2 4 :=
  batch (by decide +kernel)

theorem paid44 : Paid panel44 plan44.1 := by
  have v1 := receipts44_0.join receipts44_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section44_0 :
    Region panel44 plan44.1 0 1099511627775 4568 :=
  checked_empty (bank plan44 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut44 : Shut panel44 :=
  finish paid44 section44_0 (by decide +kernel)

/-- The two sides in comparison 46. -/
@[expose]
noncomputable def panel45 : Group := groups1.getD 24 ([],[])

/-- Suggested receipts and ordered entries for comparison 46. -/
noncomputable def plan45 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 24 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts45_0 : Batch panel45 plan45.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts45_2 : Batch panel45 plan45.1 2 4 :=
  batch (by decide +kernel)

theorem paid45 : Paid panel45 plan45.1 := by
  have v1 := receipts45_0.join receipts45_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section45_0 :
    Region panel45 plan45.1 0 1099511627775 4608 :=
  checked_empty (bank plan45 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut45 : Shut panel45 :=
  finish paid45 section45_0 (by decide +kernel)

/-- The two sides in comparison 47. -/
@[expose]
noncomputable def panel46 : Group := groups1.getD 25 ([],[])

/-- Suggested receipts and ordered entries for comparison 47. -/
noncomputable def plan46 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 25 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts46_0 : Batch panel46 plan46.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts46_2 : Batch panel46 plan46.1 2 4 :=
  batch (by decide +kernel)

theorem paid46 : Paid panel46 plan46.1 := by
  have v1 := receipts46_0.join receipts46_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section46_0 :
    Region panel46 plan46.1 0 1099511627775 4522 :=
  checked_empty (bank plan46 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut46 : Shut panel46 :=
  finish paid46 section46_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
