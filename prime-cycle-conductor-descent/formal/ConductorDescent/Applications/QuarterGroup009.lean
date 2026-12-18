module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Quarter comparisons 10 through 15

The receipts for 12 parents give 42304 records in all.
The real comparison retains 10 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 10. -/
@[expose]
noncomputable def panel9 : Group := groups0.getD 9 ([],[])

/-- Suggested receipts and ordered entries for comparison 10. -/
noncomputable def plan9 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 9 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts9_0 : Batch panel9 plan9.1 0 2 :=
  batch (by decide +kernel)

theorem paid9 : Paid panel9 plan9.1 := by
  exact paid receipts9_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section9_0 :
    Region panel9 plan9.1 0 1099511627775 5749 :=
  checked_empty (bank plan9 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut9 : Shut panel9 :=
  finish paid9 section9_0 (by decide +kernel)

/-- The two sides in comparison 11. -/
@[expose]
noncomputable def panel10 : Group := groups0.getD 10 ([],[])

/-- Suggested receipts and ordered entries for comparison 11. -/
noncomputable def plan10 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 10 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts10_0 : Batch panel10 plan10.1 0 2 :=
  batch (by decide +kernel)

theorem paid10 : Paid panel10 plan10.1 := by
  exact paid receipts10_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section10_0 :
    Region panel10 plan10.1 0 1099511627775 7408 :=
  checked_empty (bank plan10 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut10 : Shut panel10 :=
  finish paid10 section10_0 (by decide +kernel)

/-- The two sides in comparison 12. -/
@[expose]
noncomputable def panel11 : Group := groups0.getD 11 ([],[])

/-- Suggested receipts and ordered entries for comparison 12. -/
noncomputable def plan11 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 11 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts11_0 : Batch panel11 plan11.1 0 2 :=
  batch (by decide +kernel)

theorem paid11 : Paid panel11 plan11.1 := by
  exact paid receipts11_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section11_0 :
    Region panel11 plan11.1 0 1099511627775 7531 :=
  checked_empty (bank plan11 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut11 : Shut panel11 :=
  finish paid11 section11_0 (by decide +kernel)

/-- The two sides in comparison 13. -/
@[expose]
noncomputable def panel12 : Group := groups0.getD 12 ([],[])

/-- Suggested receipts and ordered entries for comparison 13. -/
noncomputable def plan12 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 12 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts12_0 : Batch panel12 plan12.1 0 2 :=
  batch (by decide +kernel)

theorem paid12 : Paid panel12 plan12.1 := by
  exact paid receipts12_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section12_0 :
    Region panel12 plan12.1 0 1099511627775 7726 :=
  checked_empty (bank plan12 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut12 : Shut panel12 :=
  finish paid12 section12_0 (by decide +kernel)

/-- The two sides in comparison 14. -/
@[expose]
noncomputable def panel13 : Group := groups0.getD 13 ([],[])

/-- Suggested receipts and ordered entries for comparison 14. -/
noncomputable def plan13 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 13 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts13_0 : Batch panel13 plan13.1 0 2 :=
  batch (by decide +kernel)

theorem paid13 : Paid panel13 plan13.1 := by
  exact paid receipts13_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section13_0 :
    Region panel13 plan13.1 0 1099511627775 6275 :=
  checked_empty (bank plan13 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut13 : Shut panel13 :=
  finish paid13 section13_0 (by decide +kernel)

/-- The two sides in comparison 15. -/
@[expose]
noncomputable def panel14 : Group := groups0.getD 14 ([],[])

/-- Suggested receipts and ordered entries for comparison 15. -/
noncomputable def plan14 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 14 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts14_0 : Batch panel14 plan14.1 0 2 :=
  batch (by decide +kernel)

theorem paid14 : Paid panel14 plan14.1 := by
  exact paid receipts14_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section14_0 :
    Region panel14 plan14.1 0 1099511627775 7615 :=
  checked_empty (bank plan14 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut14 : Shut panel14 :=
  finish paid14 section14_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
