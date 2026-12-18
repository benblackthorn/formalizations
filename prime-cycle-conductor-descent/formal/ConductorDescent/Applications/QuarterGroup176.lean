module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange10
import ConductorDescent.Applications.EighthRequests

/-!
# Quarter comparison 177

The 24 parent receipts bound the comparison by 26438 records.
The ordered comparison retains 163 records.
Of their cross comparisons, 80 orientations require a further test.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 177. -/
@[expose]
noncomputable def panel176 : Group := groups10.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 177. -/
noncomputable def plan176 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups10).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts176_0 : Batch panel176 plan176.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts176_2 : Batch panel176 plan176.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts176_4 : Batch panel176 plan176.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts176_6 : Batch panel176 plan176.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts176_8 : Batch panel176 plan176.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts176_10 : Batch panel176 plan176.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts176_12 : Batch panel176 plan176.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts176_14 : Batch panel176 plan176.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts176_16 : Batch panel176 plan176.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts176_18 : Batch panel176 plan176.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts176_20 : Batch panel176 plan176.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts176_22 : Batch panel176 plan176.1 22 24 :=
  batch (by decide +kernel)

theorem paid176 : Paid panel176 plan176.1 := by
  have v1 := receipts176_0.join receipts176_2
  have v2 := v1.join receipts176_4
  have v3 := v2.join receipts176_6
  have v4 := v3.join receipts176_8
  have v5 := v4.join receipts176_10
  have v6 := v5.join receipts176_12
  have v7 := v6.join receipts176_14
  have v8 := v7.join receipts176_16
  have v9 := v8.join receipts176_18
  have v10 := v9.join receipts176_20
  have v11 := v10.join receipts176_22
  exact paid v11 (by decide +kernel) (by decide +kernel) (by decide)

theorem settled176_0 : Settled panel176 (bank plan176 0).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section176_0 :
    Region panel176 plan176.1 0 344450247752 8500 :=
  checked (bank plan176 0) (by decide +kernel) (by decide +kernel) settled176_0

theorem section176_1 :
    Region panel176 plan176.1 344450247752 699175146264 8500 :=
  checked_empty (bank plan176 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section176_2 :
    Region panel176 plan176.1 699175146264 1055843222980 8498 :=
  checked_empty (bank plan176 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section176_3 :
    Region panel176 plan176.1 1055843222980 1099511627775 940 :=
  checked_empty (bank plan176 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut176 : Shut panel176 := by
  have s1 := Scalar.Cover.join section176_0 section176_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section176_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section176_3 (by decide) (by decide)
  exact finish paid176 s3 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
