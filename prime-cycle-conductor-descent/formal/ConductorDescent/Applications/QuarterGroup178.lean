module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange10

/-!
# Quarter comparison 179

The receipts for 16 parents give 17866 records in all.
The real comparison retains 70 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 179. -/
@[expose]
noncomputable def panel178 : Group := groups11.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 179. -/
noncomputable def plan178 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups11).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts178_0 : Batch panel178 plan178.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts178_2 : Batch panel178 plan178.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts178_4 : Batch panel178 plan178.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts178_6 : Batch panel178 plan178.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts178_8 : Batch panel178 plan178.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts178_10 : Batch panel178 plan178.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts178_12 : Batch panel178 plan178.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts178_14 : Batch panel178 plan178.1 14 16 :=
  batch (by decide +kernel)

theorem paid178 : Paid panel178 plan178.1 := by
  have v1 := receipts178_0.join receipts178_2
  have v2 := v1.join receipts178_4
  have v3 := v2.join receipts178_6
  have v4 := v3.join receipts178_8
  have v5 := v4.join receipts178_10
  have v6 := v5.join receipts178_12
  have v7 := v6.join receipts178_14
  exact paid v7 (by decide +kernel) (by decide +kernel) (by decide)

theorem section178_0 :
    Region panel178 plan178.1 0 534850430596 8498 :=
  checked_empty (bank plan178 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section178_1 :
    Region panel178 plan178.1 534850430596 1047924924220 8499 :=
  checked_empty (bank plan178 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section178_2 :
    Region panel178 plan178.1 1047924924220 1099511627775 869 :=
  checked_empty (bank plan178 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut178 : Shut panel178 := by
  have s1 := Scalar.Cover.join section178_0 section178_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section178_2 (by decide) (by decide)
  exact finish paid178 s2 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
