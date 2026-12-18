module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange10

/-!
# Quarter comparisons 175 through 176

The receipts for 12 parents give 41614 records in all.
The real comparison retains 4 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 175. -/
@[expose]
noncomputable def panel174 : Group := groups10.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 175. -/
noncomputable def plan174 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups10).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts174_0 : Batch panel174 plan174.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts174_2 : Batch panel174 plan174.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts174_4 : Batch panel174 plan174.1 4 6 :=
  batch (by decide +kernel)

theorem paid174 : Paid panel174 plan174.1 := by
  have v1 := receipts174_0.join receipts174_2
  have v2 := v1.join receipts174_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section174_0 :
    Region panel174 plan174.1 0 773858646540 15000 :=
  checked_empty (bank plan174 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section174_1 :
    Region panel174 plan174.1 773858646540 1099511627775 6049 :=
  checked_empty (bank plan174 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut174 : Shut panel174 := by
  have s1 := Scalar.Cover.join section174_0 section174_1 (by decide) (by decide)
  exact finish paid174 s1 (by decide +kernel)

/-- The two sides in comparison 176. -/
@[expose]
noncomputable def panel175 : Group := groups10.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 176. -/
noncomputable def plan175 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups10).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts175_0 : Batch panel175 plan175.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts175_2 : Batch panel175 plan175.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts175_4 : Batch panel175 plan175.1 4 6 :=
  batch (by decide +kernel)

theorem paid175 : Paid panel175 plan175.1 := by
  have v1 := receipts175_0.join receipts175_2
  have v2 := v1.join receipts175_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section175_0 :
    Region panel175 plan175.1 0 801151464178 15000 :=
  checked_empty (bank plan175 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section175_1 :
    Region panel175 plan175.1 801151464178 1099511627775 5565 :=
  checked_empty (bank plan175 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut175 : Shut panel175 := by
  have s1 := Scalar.Cover.join section175_0 section175_1 (by decide) (by decide)
  exact finish paid175 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
