module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Quarter comparisons 96 through 97

The receipts for 30 parents give 38676 records in all.
The real comparison retains 168 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 96. -/
@[expose]
noncomputable def panel95 : Group := groups4.getD 12 ([],[])

/-- Suggested receipts and ordered entries for comparison 96. -/
noncomputable def plan95 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 12 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts95_0 : Batch panel95 plan95.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts95_2 : Batch panel95 plan95.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts95_4 : Batch panel95 plan95.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts95_6 : Batch panel95 plan95.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts95_8 : Batch panel95 plan95.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts95_10 : Batch panel95 plan95.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts95_12 : Batch panel95 plan95.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts95_14 : Batch panel95 plan95.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts95_16 : Batch panel95 plan95.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts95_18 : Batch panel95 plan95.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts95_20 : Batch panel95 plan95.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts95_22 : Batch panel95 plan95.1 22 24 :=
  batch (by decide +kernel)

theorem paid95 : Paid panel95 plan95.1 := by
  have v1 := receipts95_0.join receipts95_2
  have v2 := v1.join receipts95_4
  have v3 := v2.join receipts95_6
  have v4 := v3.join receipts95_8
  have v5 := v4.join receipts95_10
  have v6 := v5.join receipts95_12
  have v7 := v6.join receipts95_14
  have v8 := v7.join receipts95_16
  have v9 := v8.join receipts95_18
  have v10 := v9.join receipts95_20
  have v11 := v10.join receipts95_22
  exact paid v11 (by decide +kernel) (by decide +kernel) (by decide)

theorem section95_0 :
    Region panel95 plan95.1 0 381860581580 8499 :=
  checked_empty (bank plan95 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section95_1 :
    Region panel95 plan95.1 381860581580 759096156396 8500 :=
  checked_empty (bank plan95 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section95_2 :
    Region panel95 plan95.1 759096156396 1099511627775 7703 :=
  checked_empty (bank plan95 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut95 : Shut panel95 := by
  have s1 := Scalar.Cover.join section95_0 section95_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section95_2 (by decide) (by decide)
  exact finish paid95 s2 (by decide +kernel)

/-- The two sides in comparison 97. -/
@[expose]
noncomputable def panel96 : Group := groups4.getD 13 ([],[])

/-- Suggested receipts and ordered entries for comparison 97. -/
noncomputable def plan96 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups4).getD 13 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts96_0 : Batch panel96 plan96.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts96_2 : Batch panel96 plan96.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts96_4 : Batch panel96 plan96.1 4 6 :=
  batch (by decide +kernel)

theorem paid96 : Paid panel96 plan96.1 := by
  have v1 := receipts96_0.join receipts96_2
  have v2 := v1.join receipts96_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section96_0 :
    Region panel96 plan96.1 0 1099511627775 13974 :=
  checked_empty (bank plan96 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut96 : Shut panel96 :=
  finish paid96 section96_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
