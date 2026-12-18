module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 64 through 68

The receipts for 16 parents give 40500 records in all.
The real comparison retains 9 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 64. -/
@[expose]
noncomputable def panel63 : Group := groups3.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 64. -/
noncomputable def plan63 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts63_0 : Batch panel63 plan63.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts63_2 : Batch panel63 plan63.1 2 4 :=
  batch (by decide +kernel)

theorem paid63 : Paid panel63 plan63.1 := by
  have v1 := receipts63_0.join receipts63_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section63_0 :
    Region panel63 plan63.1 0 1099511627775 8493 :=
  checked_empty (bank plan63 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut63 : Shut panel63 :=
  finish paid63 section63_0 (by decide +kernel)

/-- The two sides in comparison 65. -/
@[expose]
noncomputable def panel64 : Group := groups3.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 65. -/
noncomputable def plan64 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts64_0 : Batch panel64 plan64.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts64_2 : Batch panel64 plan64.1 2 4 :=
  batch (by decide +kernel)

theorem paid64 : Paid panel64 plan64.1 := by
  have v1 := receipts64_0.join receipts64_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section64_0 :
    Region panel64 plan64.1 0 1099511627775 8504 :=
  checked_empty (bank plan64 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut64 : Shut panel64 :=
  finish paid64 section64_0 (by decide +kernel)

/-- The two sides in comparison 66. -/
@[expose]
noncomputable def panel65 : Group := groups3.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 66. -/
noncomputable def plan65 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts65_0 : Batch panel65 plan65.1 0 2 :=
  batch (by decide +kernel)

theorem paid65 : Paid panel65 plan65.1 := by
  exact paid receipts65_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section65_0 :
    Region panel65 plan65.1 0 1099511627775 7496 :=
  checked_empty (bank plan65 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut65 : Shut panel65 :=
  finish paid65 section65_0 (by decide +kernel)

/-- The two sides in comparison 67. -/
@[expose]
noncomputable def panel66 : Group := groups3.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 67. -/
noncomputable def plan66 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts66_0 : Batch panel66 plan66.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts66_2 : Batch panel66 plan66.1 2 4 :=
  batch (by decide +kernel)

theorem paid66 : Paid panel66 plan66.1 := by
  have v1 := receipts66_0.join receipts66_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section66_0 :
    Region panel66 plan66.1 0 1099511627775 8521 :=
  checked_empty (bank plan66 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut66 : Shut panel66 :=
  finish paid66 section66_0 (by decide +kernel)

/-- The two sides in comparison 68. -/
@[expose]
noncomputable def panel67 : Group := groups3.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 68. -/
noncomputable def plan67 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups3).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts67_0 : Batch panel67 plan67.1 0 2 :=
  batch (by decide +kernel)

theorem paid67 : Paid panel67 plan67.1 := by
  exact paid receipts67_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section67_0 :
    Region panel67 plan67.1 0 1099511627775 7486 :=
  checked_empty (bank plan67 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut67 : Shut panel67 :=
  finish paid67 section67_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
