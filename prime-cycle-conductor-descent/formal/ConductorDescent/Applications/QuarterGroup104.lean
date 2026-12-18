module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Quarter comparisons 105 through 111

The receipts for 14 parents give 44147 records in all.
The real comparison retains 2 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 105. -/
@[expose]
noncomputable def panel104 : Group := groups5.getD 7 ([],[])

/-- Suggested receipts and ordered entries for comparison 105. -/
noncomputable def plan104 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 7 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts104_0 : Batch panel104 plan104.1 0 2 :=
  batch (by decide +kernel)

theorem paid104 : Paid panel104 plan104.1 := by
  exact paid receipts104_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section104_0 :
    Region panel104 plan104.1 0 1099511627775 6371 :=
  checked_empty (bank plan104 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut104 : Shut panel104 :=
  finish paid104 section104_0 (by decide +kernel)

/-- The two sides in comparison 106. -/
@[expose]
noncomputable def panel105 : Group := groups5.getD 8 ([],[])

/-- Suggested receipts and ordered entries for comparison 106. -/
noncomputable def plan105 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 8 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts105_0 : Batch panel105 plan105.1 0 2 :=
  batch (by decide +kernel)

theorem paid105 : Paid panel105 plan105.1 := by
  exact paid receipts105_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section105_0 :
    Region panel105 plan105.1 0 1099511627775 6189 :=
  checked_empty (bank plan105 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut105 : Shut panel105 :=
  finish paid105 section105_0 (by decide +kernel)

/-- The two sides in comparison 107. -/
@[expose]
noncomputable def panel106 : Group := groups5.getD 9 ([],[])

/-- Suggested receipts and ordered entries for comparison 107. -/
noncomputable def plan106 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 9 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts106_0 : Batch panel106 plan106.1 0 2 :=
  batch (by decide +kernel)

theorem paid106 : Paid panel106 plan106.1 := by
  exact paid receipts106_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section106_0 :
    Region panel106 plan106.1 0 1099511627775 6406 :=
  checked_empty (bank plan106 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut106 : Shut panel106 :=
  finish paid106 section106_0 (by decide +kernel)

/-- The two sides in comparison 108. -/
@[expose]
noncomputable def panel107 : Group := groups5.getD 10 ([],[])

/-- Suggested receipts and ordered entries for comparison 108. -/
noncomputable def plan107 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 10 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts107_0 : Batch panel107 plan107.1 0 2 :=
  batch (by decide +kernel)

theorem paid107 : Paid panel107 plan107.1 := by
  exact paid receipts107_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section107_0 :
    Region panel107 plan107.1 0 1099511627775 6266 :=
  checked_empty (bank plan107 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut107 : Shut panel107 :=
  finish paid107 section107_0 (by decide +kernel)

/-- The two sides in comparison 109. -/
@[expose]
noncomputable def panel108 : Group := groups5.getD 11 ([],[])

/-- Suggested receipts and ordered entries for comparison 109. -/
noncomputable def plan108 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 11 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts108_0 : Batch panel108 plan108.1 0 2 :=
  batch (by decide +kernel)

theorem paid108 : Paid panel108 plan108.1 := by
  exact paid receipts108_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section108_0 :
    Region panel108 plan108.1 0 1099511627775 6460 :=
  checked_empty (bank plan108 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut108 : Shut panel108 :=
  finish paid108 section108_0 (by decide +kernel)

/-- The two sides in comparison 110. -/
@[expose]
noncomputable def panel109 : Group := groups5.getD 12 ([],[])

/-- Suggested receipts and ordered entries for comparison 110. -/
noncomputable def plan109 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 12 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts109_0 : Batch panel109 plan109.1 0 2 :=
  batch (by decide +kernel)

theorem paid109 : Paid panel109 plan109.1 := by
  exact paid receipts109_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section109_0 :
    Region panel109 plan109.1 0 1099511627775 6369 :=
  checked_empty (bank plan109 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut109 : Shut panel109 :=
  finish paid109 section109_0 (by decide +kernel)

/-- The two sides in comparison 111. -/
@[expose]
noncomputable def panel110 : Group := groups5.getD 13 ([],[])

/-- Suggested receipts and ordered entries for comparison 111. -/
noncomputable def plan110 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 13 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts110_0 : Batch panel110 plan110.1 0 2 :=
  batch (by decide +kernel)

theorem paid110 : Paid panel110 plan110.1 := by
  exact paid receipts110_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section110_0 :
    Region panel110 plan110.1 0 1099511627775 6086 :=
  checked_empty (bank plan110 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut110 : Shut panel110 :=
  finish paid110 section110_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
