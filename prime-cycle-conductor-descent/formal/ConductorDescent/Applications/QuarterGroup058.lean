module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 59 through 60

The receipts for 12 parents give 38920 records in all.
The real comparison retains 8 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 59. -/
@[expose]
noncomputable def panel58 : Group := groups2.getD 11 ([],[])

/-- Suggested receipts and ordered entries for comparison 59. -/
noncomputable def plan58 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 11 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts58_0 : Batch panel58 plan58.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts58_2 : Batch panel58 plan58.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts58_4 : Batch panel58 plan58.1 4 6 :=
  batch (by decide +kernel)

theorem paid58 : Paid panel58 plan58.1 := by
  have v1 := receipts58_0.join receipts58_2
  have v2 := v1.join receipts58_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section58_0 :
    Region panel58 plan58.1 0 844767511008 15000 :=
  checked_empty (bank plan58 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section58_1 :
    Region panel58 plan58.1 844767511008 1099511627775 4355 :=
  checked_empty (bank plan58 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut58 : Shut panel58 := by
  have s1 := Scalar.Cover.join section58_0 section58_1 (by decide) (by decide)
  exact finish paid58 s1 (by decide +kernel)

/-- The two sides in comparison 60. -/
@[expose]
noncomputable def panel59 : Group := groups2.getD 12 ([],[])

/-- Suggested receipts and ordered entries for comparison 60. -/
noncomputable def plan59 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 12 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts59_0 : Batch panel59 plan59.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts59_2 : Batch panel59 plan59.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts59_4 : Batch panel59 plan59.1 4 6 :=
  batch (by decide +kernel)

theorem paid59 : Paid panel59 plan59.1 := by
  have v1 := receipts59_0.join receipts59_2
  have v2 := v1.join receipts59_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section59_0 :
    Region panel59 plan59.1 0 843121789270 14996 :=
  checked_empty (bank plan59 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section59_1 :
    Region panel59 plan59.1 843121789270 1099511627775 4569 :=
  checked_empty (bank plan59 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut59 : Shut panel59 := by
  have s1 := Scalar.Cover.join section59_0 section59_1 (by decide) (by decide)
  exact finish paid59 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
