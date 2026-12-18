module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Quarter comparisons 16 through 21

The receipts for 12 parents give 44646 records in all.
The real comparison retains 12 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 16. -/
@[expose]
noncomputable def panel15 : Group := groups0.getD 15 ([],[])

/-- Suggested receipts and ordered entries for comparison 16. -/
noncomputable def plan15 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 15 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts15_0 : Batch panel15 plan15.1 0 2 :=
  batch (by decide +kernel)

theorem paid15 : Paid panel15 plan15.1 := by
  exact paid receipts15_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section15_0 :
    Region panel15 plan15.1 0 1099511627775 9072 :=
  checked_empty (bank plan15 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut15 : Shut panel15 :=
  finish paid15 section15_0 (by decide +kernel)

/-- The two sides in comparison 17. -/
@[expose]
noncomputable def panel16 : Group := groups0.getD 16 ([],[])

/-- Suggested receipts and ordered entries for comparison 17. -/
noncomputable def plan16 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 16 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts16_0 : Batch panel16 plan16.1 0 2 :=
  batch (by decide +kernel)

theorem paid16 : Paid panel16 plan16.1 := by
  exact paid receipts16_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section16_0 :
    Region panel16 plan16.1 0 1099511627775 6406 :=
  checked_empty (bank plan16 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut16 : Shut panel16 :=
  finish paid16 section16_0 (by decide +kernel)

/-- The two sides in comparison 18. -/
@[expose]
noncomputable def panel17 : Group := groups0.getD 17 ([],[])

/-- Suggested receipts and ordered entries for comparison 18. -/
noncomputable def plan17 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 17 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts17_0 : Batch panel17 plan17.1 0 2 :=
  batch (by decide +kernel)

theorem paid17 : Paid panel17 plan17.1 := by
  exact paid receipts17_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section17_0 :
    Region panel17 plan17.1 0 1099511627775 7421 :=
  checked_empty (bank plan17 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut17 : Shut panel17 :=
  finish paid17 section17_0 (by decide +kernel)

/-- The two sides in comparison 19. -/
@[expose]
noncomputable def panel18 : Group := groups0.getD 18 ([],[])

/-- Suggested receipts and ordered entries for comparison 19. -/
noncomputable def plan18 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 18 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts18_0 : Batch panel18 plan18.1 0 2 :=
  batch (by decide +kernel)

theorem paid18 : Paid panel18 plan18.1 := by
  exact paid receipts18_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section18_0 :
    Region panel18 plan18.1 0 1099511627775 6350 :=
  checked_empty (bank plan18 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut18 : Shut panel18 :=
  finish paid18 section18_0 (by decide +kernel)

/-- The two sides in comparison 20. -/
@[expose]
noncomputable def panel19 : Group := groups0.getD 19 ([],[])

/-- Suggested receipts and ordered entries for comparison 20. -/
noncomputable def plan19 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 19 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts19_0 : Batch panel19 plan19.1 0 2 :=
  batch (by decide +kernel)

theorem paid19 : Paid panel19 plan19.1 := by
  exact paid receipts19_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section19_0 :
    Region panel19 plan19.1 0 1099511627775 7682 :=
  checked_empty (bank plan19 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut19 : Shut panel19 :=
  finish paid19 section19_0 (by decide +kernel)

/-- The two sides in comparison 21. -/
@[expose]
noncomputable def panel20 : Group := groups0.getD 20 ([],[])

/-- Suggested receipts and ordered entries for comparison 21. -/
noncomputable def plan20 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 20 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts20_0 : Batch panel20 plan20.1 0 2 :=
  batch (by decide +kernel)

theorem paid20 : Paid panel20 plan20.1 := by
  exact paid receipts20_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section20_0 :
    Region panel20 plan20.1 0 1099511627775 7715 :=
  checked_empty (bank plan20 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut20 : Shut panel20 :=
  finish paid20 section20_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
