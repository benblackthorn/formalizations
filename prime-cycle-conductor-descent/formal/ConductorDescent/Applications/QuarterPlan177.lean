module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange10

/-!
# Receipts for comparison 178

The 47 parent receipts bound the comparison by 162201 records.
The comparison is divided into 20 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 178. -/
@[expose]
noncomputable def panel177 : Group := groups11.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 178. -/
@[expose]
noncomputable def plan177 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups11).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts177_0 : Batch panel177 plan177.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts177_2 : Batch panel177 plan177.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts177_4 : Batch panel177 plan177.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts177_6 : Batch panel177 plan177.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts177_8 : Batch panel177 plan177.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts177_10 : Batch panel177 plan177.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts177_12 : Batch panel177 plan177.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts177_14 : Batch panel177 plan177.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts177_16 : Batch panel177 plan177.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts177_18 : Batch panel177 plan177.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts177_20 : Batch panel177 plan177.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts177_22 : Batch panel177 plan177.1 22 24 :=
  batch (by decide +kernel)

private theorem receipts177_24 : Batch panel177 plan177.1 24 26 :=
  batch (by decide +kernel)

private theorem receipts177_26 : Batch panel177 plan177.1 26 28 :=
  batch (by decide +kernel)

private theorem receipts177_28 : Batch panel177 plan177.1 28 30 :=
  batch (by decide +kernel)

private theorem receipts177_30 : Batch panel177 plan177.1 30 32 :=
  batch (by decide +kernel)

private theorem receipts177_32 : Batch panel177 plan177.1 32 34 :=
  batch (by decide +kernel)

private theorem receipts177_34 : Batch panel177 plan177.1 34 36 :=
  batch (by decide +kernel)

private theorem receipts177_36 : Batch panel177 plan177.1 36 38 :=
  batch (by decide +kernel)

private theorem receipts177_38 : Batch panel177 plan177.1 38 40 :=
  batch (by decide +kernel)

private theorem receipts177_40 : Batch panel177 plan177.1 40 42 :=
  batch (by decide +kernel)

private theorem receipts177_42 : Batch panel177 plan177.1 42 44 :=
  batch (by decide +kernel)

private theorem receipts177_44 : Batch panel177 plan177.1 44 46 :=
  batch (by decide +kernel)

private theorem receipts177_46 : Batch panel177 plan177.1 46 47 :=
  batch (by decide +kernel)

theorem paid177 : Paid panel177 plan177.1 := by
  have v1 := receipts177_0.join receipts177_2
  have v2 := v1.join receipts177_4
  have v3 := v2.join receipts177_6
  have v4 := v3.join receipts177_8
  have v5 := v4.join receipts177_10
  have v6 := v5.join receipts177_12
  have v7 := v6.join receipts177_14
  have v8 := v7.join receipts177_16
  have v9 := v8.join receipts177_18
  have v10 := v9.join receipts177_20
  have v11 := v10.join receipts177_22
  have v12 := v11.join receipts177_24
  have v13 := v12.join receipts177_26
  have v14 := v13.join receipts177_28
  have v15 := v14.join receipts177_30
  have v16 := v15.join receipts177_32
  have v17 := v16.join receipts177_34
  have v18 := v17.join receipts177_36
  have v19 := v18.join receipts177_38
  have v20 := v19.join receipts177_40
  have v21 := v20.join receipts177_42
  have v22 := v21.join receipts177_44
  have v23 := v22.join receipts177_46
  exact paid v23 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
