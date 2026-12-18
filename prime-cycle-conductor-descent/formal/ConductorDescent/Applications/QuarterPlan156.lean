module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Receipts for comparison 157

The 30 parent receipts bound the comparison by 67856 records.
The comparison is divided into 8 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 157. -/
@[expose]
noncomputable def panel156 : Group := groups7.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 157. -/
@[expose]
noncomputable def plan156 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts156_0 : Batch panel156 plan156.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts156_2 : Batch panel156 plan156.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts156_4 : Batch panel156 plan156.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts156_6 : Batch panel156 plan156.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts156_8 : Batch panel156 plan156.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts156_10 : Batch panel156 plan156.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts156_12 : Batch panel156 plan156.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts156_14 : Batch panel156 plan156.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts156_16 : Batch panel156 plan156.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts156_18 : Batch panel156 plan156.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts156_20 : Batch panel156 plan156.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts156_22 : Batch panel156 plan156.1 22 24 :=
  batch (by decide +kernel)

private theorem receipts156_24 : Batch panel156 plan156.1 24 26 :=
  batch (by decide +kernel)

private theorem receipts156_26 : Batch panel156 plan156.1 26 28 :=
  batch (by decide +kernel)

private theorem receipts156_28 : Batch panel156 plan156.1 28 30 :=
  batch (by decide +kernel)

theorem paid156 : Paid panel156 plan156.1 := by
  have v1 := receipts156_0.join receipts156_2
  have v2 := v1.join receipts156_4
  have v3 := v2.join receipts156_6
  have v4 := v3.join receipts156_8
  have v5 := v4.join receipts156_10
  have v6 := v5.join receipts156_12
  have v7 := v6.join receipts156_14
  have v8 := v7.join receipts156_16
  have v9 := v8.join receipts156_18
  have v10 := v9.join receipts156_20
  have v11 := v10.join receipts156_22
  have v12 := v11.join receipts156_24
  have v13 := v12.join receipts156_26
  have v14 := v13.join receipts156_28
  exact paid v14 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
