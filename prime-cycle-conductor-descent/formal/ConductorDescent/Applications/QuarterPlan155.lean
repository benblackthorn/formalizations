module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Receipts for comparison 156

The 30 parent receipts bound the comparison by 67459 records.
The comparison is divided into 8 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 156. -/
@[expose]
noncomputable def panel155 : Group := groups7.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 156. -/
@[expose]
noncomputable def plan155 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts155_0 : Batch panel155 plan155.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts155_2 : Batch panel155 plan155.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts155_4 : Batch panel155 plan155.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts155_6 : Batch panel155 plan155.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts155_8 : Batch panel155 plan155.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts155_10 : Batch panel155 plan155.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts155_12 : Batch panel155 plan155.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts155_14 : Batch panel155 plan155.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts155_16 : Batch panel155 plan155.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts155_18 : Batch panel155 plan155.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts155_20 : Batch panel155 plan155.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts155_22 : Batch panel155 plan155.1 22 24 :=
  batch (by decide +kernel)

private theorem receipts155_24 : Batch panel155 plan155.1 24 26 :=
  batch (by decide +kernel)

private theorem receipts155_26 : Batch panel155 plan155.1 26 28 :=
  batch (by decide +kernel)

private theorem receipts155_28 : Batch panel155 plan155.1 28 30 :=
  batch (by decide +kernel)

theorem paid155 : Paid panel155 plan155.1 := by
  have v1 := receipts155_0.join receipts155_2
  have v2 := v1.join receipts155_4
  have v3 := v2.join receipts155_6
  have v4 := v3.join receipts155_8
  have v5 := v4.join receipts155_10
  have v6 := v5.join receipts155_12
  have v7 := v6.join receipts155_14
  have v8 := v7.join receipts155_16
  have v9 := v8.join receipts155_18
  have v10 := v9.join receipts155_20
  have v11 := v10.join receipts155_22
  have v12 := v11.join receipts155_24
  have v13 := v12.join receipts155_26
  have v14 := v13.join receipts155_28
  exact paid v14 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
