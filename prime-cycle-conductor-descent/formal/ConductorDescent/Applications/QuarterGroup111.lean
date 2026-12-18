module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Quarter comparisons 112 through 118

The receipts for 15 parents give 45823 records in all.
The real comparison retains 19 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 112. -/
@[expose]
noncomputable def panel111 : Group := groups5.getD 14 ([],[])

/-- Suggested receipts and ordered entries for comparison 112. -/
noncomputable def plan111 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 14 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts111_0 : Batch panel111 plan111.1 0 2 :=
  batch (by decide +kernel)

theorem paid111 : Paid panel111 plan111.1 := by
  exact paid receipts111_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section111_0 :
    Region panel111 plan111.1 0 1099511627775 6205 :=
  checked_empty (bank plan111 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut111 : Shut panel111 :=
  finish paid111 section111_0 (by decide +kernel)

/-- The two sides in comparison 113. -/
@[expose]
noncomputable def panel112 : Group := groups5.getD 15 ([],[])

/-- Suggested receipts and ordered entries for comparison 113. -/
noncomputable def plan112 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 15 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts112_0 : Batch panel112 plan112.1 0 2 :=
  batch (by decide +kernel)

theorem paid112 : Paid panel112 plan112.1 := by
  exact paid receipts112_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section112_0 :
    Region panel112 plan112.1 0 1099511627775 8637 :=
  checked_empty (bank plan112 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut112 : Shut panel112 :=
  finish paid112 section112_0 (by decide +kernel)

/-- The two sides in comparison 114. -/
@[expose]
noncomputable def panel113 : Group := groups5.getD 16 ([],[])

/-- Suggested receipts and ordered entries for comparison 114. -/
noncomputable def plan113 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 16 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts113_0 : Batch panel113 plan113.1 0 2 :=
  batch (by decide +kernel)

theorem paid113 : Paid panel113 plan113.1 := by
  exact paid receipts113_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section113_0 :
    Region panel113 plan113.1 0 1099511627775 6192 :=
  checked_empty (bank plan113 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut113 : Shut panel113 :=
  finish paid113 section113_0 (by decide +kernel)

/-- The two sides in comparison 115. -/
@[expose]
noncomputable def panel114 : Group := groups5.getD 17 ([],[])

/-- Suggested receipts and ordered entries for comparison 115. -/
noncomputable def plan114 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 17 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts114_0 : Batch panel114 plan114.1 0 2 :=
  batch (by decide +kernel)

theorem paid114 : Paid panel114 plan114.1 := by
  exact paid receipts114_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section114_0 :
    Region panel114 plan114.1 0 1099511627775 6295 :=
  checked_empty (bank plan114 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut114 : Shut panel114 :=
  finish paid114 section114_0 (by decide +kernel)

/-- The two sides in comparison 116. -/
@[expose]
noncomputable def panel115 : Group := groups5.getD 18 ([],[])

/-- Suggested receipts and ordered entries for comparison 116. -/
noncomputable def plan115 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 18 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts115_0 : Batch panel115 plan115.1 0 2 :=
  batch (by decide +kernel)

theorem paid115 : Paid panel115 plan115.1 := by
  exact paid receipts115_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section115_0 :
    Region panel115 plan115.1 0 1099511627775 7669 :=
  checked_empty (bank plan115 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut115 : Shut panel115 :=
  finish paid115 section115_0 (by decide +kernel)

/-- The two sides in comparison 117. -/
@[expose]
noncomputable def panel116 : Group := groups5.getD 19 ([],[])

/-- Suggested receipts and ordered entries for comparison 117. -/
noncomputable def plan116 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 19 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts116_0 : Batch panel116 plan116.1 0 2 :=
  batch (by decide +kernel)

theorem paid116 : Paid panel116 plan116.1 := by
  exact paid receipts116_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section116_0 :
    Region panel116 plan116.1 0 1099511627775 6498 :=
  checked_empty (bank plan116 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut116 : Shut panel116 :=
  finish paid116 section116_0 (by decide +kernel)

/-- The two sides in comparison 118. -/
@[expose]
noncomputable def panel117 : Group := groups5.getD 20 ([],[])

/-- Suggested receipts and ordered entries for comparison 118. -/
noncomputable def plan117 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 20 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts117_0 : Batch panel117 plan117.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts117_2 : Batch panel117 plan117.1 2 3 :=
  batch (by decide +kernel)

theorem paid117 : Paid panel117 plan117.1 := by
  have v1 := receipts117_0.join receipts117_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section117_0 :
    Region panel117 plan117.1 0 1099511627775 4327 :=
  checked_empty (bank plan117 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut117 : Shut panel117 :=
  finish paid117 section117_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
