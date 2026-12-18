module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange2

/-!
# Quarter comparisons 61 through 62

The receipts for 30 parents give 44539 records in all.
The real comparison retains 186 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 61. -/
@[expose]
noncomputable def panel60 : Group := groups2.getD 13 ([],[])

/-- Suggested receipts and ordered entries for comparison 61. -/
noncomputable def plan60 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 13 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts60_0 : Batch panel60 plan60.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts60_2 : Batch panel60 plan60.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts60_4 : Batch panel60 plan60.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts60_6 : Batch panel60 plan60.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts60_8 : Batch panel60 plan60.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts60_10 : Batch panel60 plan60.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts60_12 : Batch panel60 plan60.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts60_14 : Batch panel60 plan60.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts60_16 : Batch panel60 plan60.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts60_18 : Batch panel60 plan60.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts60_20 : Batch panel60 plan60.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts60_22 : Batch panel60 plan60.1 22 24 :=
  batch (by decide +kernel)

theorem paid60 : Paid panel60 plan60.1 := by
  have v1 := receipts60_0.join receipts60_2
  have v2 := v1.join receipts60_4
  have v3 := v2.join receipts60_6
  have v4 := v3.join receipts60_8
  have v5 := v4.join receipts60_10
  have v6 := v5.join receipts60_12
  have v7 := v6.join receipts60_14
  have v8 := v7.join receipts60_16
  have v9 := v8.join receipts60_18
  have v10 := v9.join receipts60_20
  have v11 := v10.join receipts60_22
  exact paid v11 (by decide +kernel) (by decide +kernel) (by decide)

theorem section60_0 :
    Region panel60 plan60.1 0 373636591884 8500 :=
  checked_empty (bank plan60 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section60_1 :
    Region panel60 plan60.1 373636591884 754233801660 8499 :=
  checked_empty (bank plan60 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section60_2 :
    Region panel60 plan60.1 754233801660 1099511627775 7730 :=
  checked_empty (bank plan60 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut60 : Shut panel60 := by
  have s1 := Scalar.Cover.join section60_0 section60_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section60_2 (by decide) (by decide)
  exact finish paid60 s2 (by decide +kernel)

/-- The two sides in comparison 62. -/
@[expose]
noncomputable def panel61 : Group := groups2.getD 14 ([],[])

/-- Suggested receipts and ordered entries for comparison 62. -/
noncomputable def plan61 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups2).getD 14 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts61_0 : Batch panel61 plan61.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts61_2 : Batch panel61 plan61.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts61_4 : Batch panel61 plan61.1 4 6 :=
  batch (by decide +kernel)

theorem paid61 : Paid panel61 plan61.1 := by
  have v1 := receipts61_0.join receipts61_2
  have v2 := v1.join receipts61_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section61_0 :
    Region panel61 plan61.1 0 839684358740 15000 :=
  checked_empty (bank plan61 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section61_1 :
    Region panel61 plan61.1 839684358740 1099511627775 4810 :=
  checked_empty (bank plan61 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut61 : Shut panel61 := by
  have s1 := Scalar.Cover.join section61_0 section61_1 (by decide) (by decide)
  exact finish paid61 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
