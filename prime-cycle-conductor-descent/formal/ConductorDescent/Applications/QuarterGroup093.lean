module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Quarter comparisons 94 through 95

The receipts for 8 parents give 25988 records in all.
The real comparison retains 4 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 94. -/
@[expose]
noncomputable def panel93 : Group := groups4.getD 10 ([],[])

/-- Suggested receipts and ordered entries for comparison 94. -/
noncomputable def plan93 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 10 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts93_0 : Batch panel93 plan93.1 0 2 :=
  batch (by decide +kernel)

theorem paid93 : Paid panel93 plan93.1 := by
  exact paid receipts93_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section93_0 :
    Region panel93 plan93.1 0 1099511627775 6625 :=
  checked_empty (bank plan93 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut93 : Shut panel93 :=
  finish paid93 section93_0 (by decide +kernel)

/-- The two sides in comparison 95. -/
@[expose]
noncomputable def panel94 : Group := groups4.getD 11 ([],[])

/-- Suggested receipts and ordered entries for comparison 95. -/
noncomputable def plan94 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 11 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts94_0 : Batch panel94 plan94.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts94_2 : Batch panel94 plan94.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts94_4 : Batch panel94 plan94.1 4 6 :=
  batch (by decide +kernel)

theorem paid94 : Paid panel94 plan94.1 := by
  have v1 := receipts94_0.join receipts94_2
  have v2 := v1.join receipts94_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section94_0 :
    Region panel94 plan94.1 0 849030974760 14998 :=
  checked_empty (bank plan94 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section94_1 :
    Region panel94 plan94.1 849030974760 1099511627775 4365 :=
  checked_empty (bank plan94 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut94 : Shut panel94 := by
  have s1 := Scalar.Cover.join section94_0 section94_1 (by decide) (by decide)
  exact finish paid94 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
