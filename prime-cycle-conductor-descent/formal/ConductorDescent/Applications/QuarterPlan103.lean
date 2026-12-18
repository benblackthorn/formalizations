module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange4

/-!
# Receipts for comparison 104

The 40 parent receipts bound the comparison by 44540 records.
The comparison is divided into 6 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 104. -/
@[expose]
noncomputable def panel103 : Group := groups5.getD 6 ([],[])

/-- Suggested receipts and ordered entries for comparison 104. -/
@[expose]
noncomputable def plan103 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups5).getD 6 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts103_0 : Batch panel103 plan103.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts103_2 : Batch panel103 plan103.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts103_4 : Batch panel103 plan103.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts103_6 : Batch panel103 plan103.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts103_8 : Batch panel103 plan103.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts103_10 : Batch panel103 plan103.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts103_12 : Batch panel103 plan103.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts103_14 : Batch panel103 plan103.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts103_16 : Batch panel103 plan103.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts103_18 : Batch panel103 plan103.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts103_20 : Batch panel103 plan103.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts103_22 : Batch panel103 plan103.1 22 24 :=
  batch (by decide +kernel)

private theorem receipts103_24 : Batch panel103 plan103.1 24 26 :=
  batch (by decide +kernel)

private theorem receipts103_26 : Batch panel103 plan103.1 26 28 :=
  batch (by decide +kernel)

private theorem receipts103_28 : Batch panel103 plan103.1 28 30 :=
  batch (by decide +kernel)

private theorem receipts103_30 : Batch panel103 plan103.1 30 32 :=
  batch (by decide +kernel)

private theorem receipts103_32 : Batch panel103 plan103.1 32 34 :=
  batch (by decide +kernel)

private theorem receipts103_34 : Batch panel103 plan103.1 34 36 :=
  batch (by decide +kernel)

private theorem receipts103_36 : Batch panel103 plan103.1 36 38 :=
  batch (by decide +kernel)

private theorem receipts103_38 : Batch panel103 plan103.1 38 40 :=
  batch (by decide +kernel)

theorem paid103 : Paid panel103 plan103.1 := by
  have v1 := receipts103_0.join receipts103_2
  have v2 := v1.join receipts103_4
  have v3 := v2.join receipts103_6
  have v4 := v3.join receipts103_8
  have v5 := v4.join receipts103_10
  have v6 := v5.join receipts103_12
  have v7 := v6.join receipts103_14
  have v8 := v7.join receipts103_16
  have v9 := v8.join receipts103_18
  have v10 := v9.join receipts103_20
  have v11 := v10.join receipts103_22
  have v12 := v11.join receipts103_24
  have v13 := v12.join receipts103_26
  have v14 := v13.join receipts103_28
  have v15 := v14.join receipts103_30
  have v16 := v15.join receipts103_32
  have v17 := v16.join receipts103_34
  have v18 := v17.join receipts103_36
  have v19 := v18.join receipts103_38
  exact paid v19 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
