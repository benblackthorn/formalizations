module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange8

/-!
# Receipts for comparison 167

The 50 parent receipts bound the comparison by 63112 records.
The comparison is divided into 8 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 167. -/
@[expose]
noncomputable def panel166 : Group := groups9.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 167. -/
@[expose]
noncomputable def plan166 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups9).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts166_0 : Batch panel166 plan166.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts166_2 : Batch panel166 plan166.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts166_4 : Batch panel166 plan166.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts166_6 : Batch panel166 plan166.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts166_8 : Batch panel166 plan166.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts166_10 : Batch panel166 plan166.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts166_12 : Batch panel166 plan166.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts166_14 : Batch panel166 plan166.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts166_16 : Batch panel166 plan166.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts166_18 : Batch panel166 plan166.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts166_20 : Batch panel166 plan166.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts166_22 : Batch panel166 plan166.1 22 24 :=
  batch (by decide +kernel)

private theorem receipts166_24 : Batch panel166 plan166.1 24 26 :=
  batch (by decide +kernel)

private theorem receipts166_26 : Batch panel166 plan166.1 26 28 :=
  batch (by decide +kernel)

private theorem receipts166_28 : Batch panel166 plan166.1 28 30 :=
  batch (by decide +kernel)

private theorem receipts166_30 : Batch panel166 plan166.1 30 32 :=
  batch (by decide +kernel)

private theorem receipts166_32 : Batch panel166 plan166.1 32 34 :=
  batch (by decide +kernel)

private theorem receipts166_34 : Batch panel166 plan166.1 34 36 :=
  batch (by decide +kernel)

private theorem receipts166_36 : Batch panel166 plan166.1 36 38 :=
  batch (by decide +kernel)

private theorem receipts166_38 : Batch panel166 plan166.1 38 40 :=
  batch (by decide +kernel)

private theorem receipts166_40 : Batch panel166 plan166.1 40 42 :=
  batch (by decide +kernel)

private theorem receipts166_42 : Batch panel166 plan166.1 42 44 :=
  batch (by decide +kernel)

private theorem receipts166_44 : Batch panel166 plan166.1 44 46 :=
  batch (by decide +kernel)

private theorem receipts166_46 : Batch panel166 plan166.1 46 48 :=
  batch (by decide +kernel)

private theorem receipts166_48 : Batch panel166 plan166.1 48 50 :=
  batch (by decide +kernel)

theorem paid166 : Paid panel166 plan166.1 := by
  have v1 := receipts166_0.join receipts166_2
  have v2 := v1.join receipts166_4
  have v3 := v2.join receipts166_6
  have v4 := v3.join receipts166_8
  have v5 := v4.join receipts166_10
  have v6 := v5.join receipts166_12
  have v7 := v6.join receipts166_14
  have v8 := v7.join receipts166_16
  have v9 := v8.join receipts166_18
  have v10 := v9.join receipts166_20
  have v11 := v10.join receipts166_22
  have v12 := v11.join receipts166_24
  have v13 := v12.join receipts166_26
  have v14 := v13.join receipts166_28
  have v15 := v14.join receipts166_30
  have v16 := v15.join receipts166_32
  have v17 := v16.join receipts166_34
  have v18 := v17.join receipts166_36
  have v19 := v18.join receipts166_38
  have v20 := v19.join receipts166_40
  have v21 := v20.join receipts166_42
  have v22 := v21.join receipts166_44
  have v23 := v22.join receipts166_46
  have v24 := v23.join receipts166_48
  exact paid v24 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
