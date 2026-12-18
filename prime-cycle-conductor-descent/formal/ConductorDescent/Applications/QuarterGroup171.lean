module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange10

/-!
# Quarter comparison 172

The receipts for 16 parents give 30154 records in all.
The real comparison retains 0 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 172. -/
@[expose]
noncomputable def panel171 : Group := groups10.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 172. -/
noncomputable def plan171 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups10).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts171_0 : Batch panel171 plan171.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts171_2 : Batch panel171 plan171.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts171_4 : Batch panel171 plan171.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts171_6 : Batch panel171 plan171.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts171_8 : Batch panel171 plan171.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts171_10 : Batch panel171 plan171.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts171_12 : Batch panel171 plan171.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts171_14 : Batch panel171 plan171.1 14 16 :=
  batch (by decide +kernel)

theorem paid171 : Paid panel171 plan171.1 := by
  have v1 := receipts171_0.join receipts171_2
  have v2 := v1.join receipts171_4
  have v3 := v2.join receipts171_6
  have v4 := v3.join receipts171_8
  have v5 := v4.join receipts171_10
  have v6 := v5.join receipts171_12
  have v7 := v6.join receipts171_14
  exact paid v7 (by decide +kernel) (by decide +kernel) (by decide)

theorem section171_0 :
    Region panel171 plan171.1 0 559192330924 15000 :=
  checked_empty (bank plan171 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section171_1 :
    Region panel171 plan171.1 559192330924 1092505749612 14997 :=
  checked_empty (bank plan171 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section171_2 :
    Region panel171 plan171.1 1092505749612 1099511627775 157 :=
  checked_empty (bank plan171 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut171 : Shut panel171 := by
  have s1 := Scalar.Cover.join section171_0 section171_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section171_2 (by decide) (by decide)
  exact finish paid171 s2 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
