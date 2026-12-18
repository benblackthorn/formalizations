module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Quarter comparisons 33 through 38

The receipts for 18 parents give 47769 records in all.
The real comparison retains 10 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 33. -/
@[expose]
noncomputable def panel32 : Group := groups1.getD 11 ([],[])

/-- Suggested receipts and ordered entries for comparison 33. -/
noncomputable def plan32 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 11 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts32_0 : Batch panel32 plan32.1 0 2 :=
  batch (by decide +kernel)

theorem paid32 : Paid panel32 plan32.1 := by
  exact paid receipts32_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section32_0 :
    Region panel32 plan32.1 0 1099511627775 8983 :=
  checked_empty (bank plan32 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut32 : Shut panel32 :=
  finish paid32 section32_0 (by decide +kernel)

/-- The two sides in comparison 34. -/
@[expose]
noncomputable def panel33 : Group := groups1.getD 12 ([],[])

/-- Suggested receipts and ordered entries for comparison 34. -/
noncomputable def plan33 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 12 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts33_0 : Batch panel33 plan33.1 0 2 :=
  batch (by decide +kernel)

theorem paid33 : Paid panel33 plan33.1 := by
  exact paid receipts33_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section33_0 :
    Region panel33 plan33.1 0 1099511627775 5641 :=
  checked_empty (bank plan33 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut33 : Shut panel33 :=
  finish paid33 section33_0 (by decide +kernel)

/-- The two sides in comparison 35. -/
@[expose]
noncomputable def panel34 : Group := groups1.getD 13 ([],[])

/-- Suggested receipts and ordered entries for comparison 35. -/
noncomputable def plan34 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 13 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts34_0 : Batch panel34 plan34.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts34_2 : Batch panel34 plan34.1 2 4 :=
  batch (by decide +kernel)

theorem paid34 : Paid panel34 plan34.1 := by
  have v1 := receipts34_0.join receipts34_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section34_0 :
    Region panel34 plan34.1 0 1099511627775 8409 :=
  checked_empty (bank plan34 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut34 : Shut panel34 :=
  finish paid34 section34_0 (by decide +kernel)

/-- The two sides in comparison 36. -/
@[expose]
noncomputable def panel35 : Group := groups1.getD 14 ([],[])

/-- Suggested receipts and ordered entries for comparison 36. -/
noncomputable def plan35 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 14 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts35_0 : Batch panel35 plan35.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts35_2 : Batch panel35 plan35.1 2 4 :=
  batch (by decide +kernel)

theorem paid35 : Paid panel35 plan35.1 := by
  have v1 := receipts35_0.join receipts35_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section35_0 :
    Region panel35 plan35.1 0 1099511627775 8728 :=
  checked_empty (bank plan35 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut35 : Shut panel35 :=
  finish paid35 section35_0 (by decide +kernel)

/-- The two sides in comparison 37. -/
@[expose]
noncomputable def panel36 : Group := groups1.getD 15 ([],[])

/-- Suggested receipts and ordered entries for comparison 37. -/
noncomputable def plan36 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 15 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts36_0 : Batch panel36 plan36.1 0 2 :=
  batch (by decide +kernel)

theorem paid36 : Paid panel36 plan36.1 := by
  exact paid receipts36_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section36_0 :
    Region panel36 plan36.1 0 1099511627775 7608 :=
  checked_empty (bank plan36 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut36 : Shut panel36 :=
  finish paid36 section36_0 (by decide +kernel)

/-- The two sides in comparison 38. -/
@[expose]
noncomputable def panel37 : Group := groups1.getD 16 ([],[])

/-- Suggested receipts and ordered entries for comparison 38. -/
noncomputable def plan37 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups1).getD 16 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts37_0 : Batch panel37 plan37.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts37_2 : Batch panel37 plan37.1 2 4 :=
  batch (by decide +kernel)

theorem paid37 : Paid panel37 plan37.1 := by
  have v1 := receipts37_0.join receipts37_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section37_0 :
    Region panel37 plan37.1 0 1099511627775 8400 :=
  checked_empty (bank plan37 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut37 : Shut panel37 :=
  finish paid37 section37_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
