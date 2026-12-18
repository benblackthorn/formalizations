module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Receipts for comparison 2

The 50 parent receipts bound the comparison by 63623 records.
The comparison is divided into 8 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 2. -/
@[expose]
noncomputable def panel1 : Group := groups0.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 2. -/
@[expose]
noncomputable def plan1 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts1_0 : Batch panel1 plan1.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts1_2 : Batch panel1 plan1.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts1_4 : Batch panel1 plan1.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts1_6 : Batch panel1 plan1.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts1_8 : Batch panel1 plan1.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts1_10 : Batch panel1 plan1.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts1_12 : Batch panel1 plan1.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts1_14 : Batch panel1 plan1.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts1_16 : Batch panel1 plan1.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts1_18 : Batch panel1 plan1.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts1_20 : Batch panel1 plan1.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts1_22 : Batch panel1 plan1.1 22 24 :=
  batch (by decide +kernel)

private theorem receipts1_24 : Batch panel1 plan1.1 24 26 :=
  batch (by decide +kernel)

private theorem receipts1_26 : Batch panel1 plan1.1 26 28 :=
  batch (by decide +kernel)

private theorem receipts1_28 : Batch panel1 plan1.1 28 30 :=
  batch (by decide +kernel)

private theorem receipts1_30 : Batch panel1 plan1.1 30 32 :=
  batch (by decide +kernel)

private theorem receipts1_32 : Batch panel1 plan1.1 32 34 :=
  batch (by decide +kernel)

private theorem receipts1_34 : Batch panel1 plan1.1 34 36 :=
  batch (by decide +kernel)

private theorem receipts1_36 : Batch panel1 plan1.1 36 38 :=
  batch (by decide +kernel)

private theorem receipts1_38 : Batch panel1 plan1.1 38 40 :=
  batch (by decide +kernel)

private theorem receipts1_40 : Batch panel1 plan1.1 40 42 :=
  batch (by decide +kernel)

private theorem receipts1_42 : Batch panel1 plan1.1 42 44 :=
  batch (by decide +kernel)

private theorem receipts1_44 : Batch panel1 plan1.1 44 46 :=
  batch (by decide +kernel)

private theorem receipts1_46 : Batch panel1 plan1.1 46 48 :=
  batch (by decide +kernel)

private theorem receipts1_48 : Batch panel1 plan1.1 48 50 :=
  batch (by decide +kernel)

theorem paid1 : Paid panel1 plan1.1 := by
  have v1 := receipts1_0.join receipts1_2
  have v2 := v1.join receipts1_4
  have v3 := v2.join receipts1_6
  have v4 := v3.join receipts1_8
  have v5 := v4.join receipts1_10
  have v6 := v5.join receipts1_12
  have v7 := v6.join receipts1_14
  have v8 := v7.join receipts1_16
  have v9 := v8.join receipts1_18
  have v10 := v9.join receipts1_20
  have v11 := v10.join receipts1_22
  have v12 := v11.join receipts1_24
  have v13 := v12.join receipts1_26
  have v14 := v13.join receipts1_28
  have v15 := v14.join receipts1_30
  have v16 := v15.join receipts1_32
  have v17 := v16.join receipts1_34
  have v18 := v17.join receipts1_36
  have v19 := v18.join receipts1_38
  have v20 := v19.join receipts1_40
  have v21 := v20.join receipts1_42
  have v22 := v21.join receipts1_44
  have v23 := v22.join receipts1_46
  have v24 := v23.join receipts1_48
  exact paid v24 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
