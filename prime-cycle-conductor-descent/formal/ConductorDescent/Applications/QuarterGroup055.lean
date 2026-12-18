module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 56 through 58

The receipts for 14 parents give 44545 records in all.
The real comparison retains 6 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 56. -/
@[expose]
noncomputable def panel55 : Group := groups2.getD 8 ([],[])

/-- Suggested receipts and ordered entries for comparison 56. -/
noncomputable def plan55 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 8 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts55_0 : Batch panel55 plan55.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts55_2 : Batch panel55 plan55.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts55_4 : Batch panel55 plan55.1 4 6 :=
  batch (by decide +kernel)

theorem paid55 : Paid panel55 plan55.1 := by
  have v1 := receipts55_0.join receipts55_2
  have v2 := v1.join receipts55_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section55_0 :
    Region panel55 plan55.1 0 847816487776 15000 :=
  checked_empty (bank plan55 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section55_1 :
    Region panel55 plan55.1 847816487776 1099511627775 4309 :=
  checked_empty (bank plan55 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut55 : Shut panel55 := by
  have s1 := Scalar.Cover.join section55_0 section55_1 (by decide) (by decide)
  exact finish paid55 s1 (by decide +kernel)

/-- The two sides in comparison 57. -/
@[expose]
noncomputable def panel56 : Group := groups2.getD 9 ([],[])

/-- Suggested receipts and ordered entries for comparison 57. -/
noncomputable def plan56 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 9 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts56_0 : Batch panel56 plan56.1 0 2 :=
  batch (by decide +kernel)

theorem paid56 : Paid panel56 plan56.1 := by
  exact paid receipts56_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section56_0 :
    Region panel56 plan56.1 0 1099511627775 5798 :=
  checked_empty (bank plan56 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut56 : Shut panel56 :=
  finish paid56 section56_0 (by decide +kernel)

/-- The two sides in comparison 58. -/
@[expose]
noncomputable def panel57 : Group := groups2.getD 10 ([],[])

/-- Suggested receipts and ordered entries for comparison 58. -/
noncomputable def plan57 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 10 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts57_0 : Batch panel57 plan57.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts57_2 : Batch panel57 plan57.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts57_4 : Batch panel57 plan57.1 4 6 :=
  batch (by decide +kernel)

theorem paid57 : Paid panel57 plan57.1 := by
  have v1 := receipts57_0.join receipts57_2
  have v2 := v1.join receipts57_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section57_0 :
    Region panel57 plan57.1 0 845721973520 15000 :=
  checked_empty (bank plan57 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section57_1 :
    Region panel57 plan57.1 845721973520 1099511627775 4438 :=
  checked_empty (bank plan57 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut57 : Shut panel57 := by
  have s1 := Scalar.Cover.join section57_0 section57_1 (by decide) (by decide)
  exact finish paid57 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
