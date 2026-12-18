module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange8

/-!
# Receipts for comparison 166

The 50 parent receipts bound the comparison by 63407 records.
The comparison is divided into 8 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 166. -/
@[expose]
noncomputable def panel165 : Group := groups8.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 166. -/
@[expose]
noncomputable def plan165 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups8).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts165_0 : Batch panel165 plan165.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts165_2 : Batch panel165 plan165.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts165_4 : Batch panel165 plan165.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts165_6 : Batch panel165 plan165.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts165_8 : Batch panel165 plan165.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts165_10 : Batch panel165 plan165.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts165_12 : Batch panel165 plan165.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts165_14 : Batch panel165 plan165.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts165_16 : Batch panel165 plan165.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts165_18 : Batch panel165 plan165.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts165_20 : Batch panel165 plan165.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts165_22 : Batch panel165 plan165.1 22 24 :=
  batch (by decide +kernel)

private theorem receipts165_24 : Batch panel165 plan165.1 24 26 :=
  batch (by decide +kernel)

private theorem receipts165_26 : Batch panel165 plan165.1 26 28 :=
  batch (by decide +kernel)

private theorem receipts165_28 : Batch panel165 plan165.1 28 30 :=
  batch (by decide +kernel)

private theorem receipts165_30 : Batch panel165 plan165.1 30 32 :=
  batch (by decide +kernel)

private theorem receipts165_32 : Batch panel165 plan165.1 32 34 :=
  batch (by decide +kernel)

private theorem receipts165_34 : Batch panel165 plan165.1 34 36 :=
  batch (by decide +kernel)

private theorem receipts165_36 : Batch panel165 plan165.1 36 38 :=
  batch (by decide +kernel)

private theorem receipts165_38 : Batch panel165 plan165.1 38 40 :=
  batch (by decide +kernel)

private theorem receipts165_40 : Batch panel165 plan165.1 40 42 :=
  batch (by decide +kernel)

private theorem receipts165_42 : Batch panel165 plan165.1 42 44 :=
  batch (by decide +kernel)

private theorem receipts165_44 : Batch panel165 plan165.1 44 46 :=
  batch (by decide +kernel)

private theorem receipts165_46 : Batch panel165 plan165.1 46 48 :=
  batch (by decide +kernel)

private theorem receipts165_48 : Batch panel165 plan165.1 48 50 :=
  batch (by decide +kernel)

theorem paid165 : Paid panel165 plan165.1 := by
  have v1 := receipts165_0.join receipts165_2
  have v2 := v1.join receipts165_4
  have v3 := v2.join receipts165_6
  have v4 := v3.join receipts165_8
  have v5 := v4.join receipts165_10
  have v6 := v5.join receipts165_12
  have v7 := v6.join receipts165_14
  have v8 := v7.join receipts165_16
  have v9 := v8.join receipts165_18
  have v10 := v9.join receipts165_20
  have v11 := v10.join receipts165_22
  have v12 := v11.join receipts165_24
  have v13 := v12.join receipts165_26
  have v14 := v13.join receipts165_28
  have v15 := v14.join receipts165_30
  have v16 := v15.join receipts165_32
  have v17 := v16.join receipts165_34
  have v18 := v17.join receipts165_36
  have v19 := v18.join receipts165_38
  have v20 := v19.join receipts165_40
  have v21 := v20.join receipts165_42
  have v22 := v21.join receipts165_44
  have v23 := v22.join receipts165_46
  have v24 := v23.join receipts165_48
  exact paid v24 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
