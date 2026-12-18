module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 147 through 148

The receipts for 12 parents give 38255 records in all.
The real comparison retains 6 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 147. -/
@[expose]
noncomputable def panel146 : Group := groups6.getD 28 ([],[])

/-- Suggested receipts and ordered entries for comparison 147. -/
noncomputable def plan146 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 28 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts146_0 : Batch panel146 plan146.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts146_2 : Batch panel146 plan146.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts146_4 : Batch panel146 plan146.1 4 6 :=
  batch (by decide +kernel)

theorem paid146 : Paid panel146 plan146.1 := by
  have v1 := receipts146_0.join receipts146_2
  have v2 := v1.join receipts146_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section146_0 :
    Region panel146 plan146.1 0 884942110346 14998 :=
  checked_empty (bank plan146 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section146_1 :
    Region panel146 plan146.1 884942110346 1099511627775 3701 :=
  checked_empty (bank plan146 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut146 : Shut panel146 := by
  have s1 := Scalar.Cover.join section146_0 section146_1 (by decide) (by decide)
  exact finish paid146 s1 (by decide +kernel)

/-- The two sides in comparison 148. -/
@[expose]
noncomputable def panel147 : Group := groups6.getD 29 ([],[])

/-- Suggested receipts and ordered entries for comparison 148. -/
noncomputable def plan147 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 29 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts147_0 : Batch panel147 plan147.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts147_2 : Batch panel147 plan147.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts147_4 : Batch panel147 plan147.1 4 6 :=
  batch (by decide +kernel)

theorem paid147 : Paid panel147 plan147.1 := by
  have v1 := receipts147_0.join receipts147_2
  have v2 := v1.join receipts147_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section147_0 :
    Region panel147 plan147.1 0 836007976840 15000 :=
  checked_empty (bank plan147 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section147_1 :
    Region panel147 plan147.1 836007976840 1099511627775 4556 :=
  checked_empty (bank plan147 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut147 : Shut panel147 := by
  have s1 := Scalar.Cover.join section147_0 section147_1 (by decide) (by decide)
  exact finish paid147 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
