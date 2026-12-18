module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange12

/-!
# Receipts for comparison 180

The 113 parent receipts bound the comparison by 279960 records.
The comparison is divided into 39 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 180. -/
@[expose]
noncomputable def panel179 : Group := groups12.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 180. -/
@[expose]
noncomputable def plan179 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups12).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts179_0 : Batch panel179 plan179.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts179_2 : Batch panel179 plan179.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts179_4 : Batch panel179 plan179.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts179_6 : Batch panel179 plan179.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts179_8 : Batch panel179 plan179.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts179_10 : Batch panel179 plan179.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts179_12 : Batch panel179 plan179.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts179_14 : Batch panel179 plan179.1 14 16 :=
  batch (by decide +kernel)

private theorem receipts179_16 : Batch panel179 plan179.1 16 18 :=
  batch (by decide +kernel)

private theorem receipts179_18 : Batch panel179 plan179.1 18 20 :=
  batch (by decide +kernel)

private theorem receipts179_20 : Batch panel179 plan179.1 20 22 :=
  batch (by decide +kernel)

private theorem receipts179_22 : Batch panel179 plan179.1 22 24 :=
  batch (by decide +kernel)

private theorem receipts179_24 : Batch panel179 plan179.1 24 26 :=
  batch (by decide +kernel)

private theorem receipts179_26 : Batch panel179 plan179.1 26 28 :=
  batch (by decide +kernel)

private theorem receipts179_28 : Batch panel179 plan179.1 28 30 :=
  batch (by decide +kernel)

private theorem receipts179_30 : Batch panel179 plan179.1 30 32 :=
  batch (by decide +kernel)

private theorem receipts179_32 : Batch panel179 plan179.1 32 34 :=
  batch (by decide +kernel)

private theorem receipts179_34 : Batch panel179 plan179.1 34 36 :=
  batch (by decide +kernel)

private theorem receipts179_36 : Batch panel179 plan179.1 36 38 :=
  batch (by decide +kernel)

private theorem receipts179_38 : Batch panel179 plan179.1 38 40 :=
  batch (by decide +kernel)

private theorem receipts179_40 : Batch panel179 plan179.1 40 42 :=
  batch (by decide +kernel)

private theorem receipts179_42 : Batch panel179 plan179.1 42 44 :=
  batch (by decide +kernel)

private theorem receipts179_44 : Batch panel179 plan179.1 44 46 :=
  batch (by decide +kernel)

private theorem receipts179_46 : Batch panel179 plan179.1 46 48 :=
  batch (by decide +kernel)

private theorem receipts179_48 : Batch panel179 plan179.1 48 50 :=
  batch (by decide +kernel)

private theorem receipts179_50 : Batch panel179 plan179.1 50 52 :=
  batch (by decide +kernel)

private theorem receipts179_52 : Batch panel179 plan179.1 52 54 :=
  batch (by decide +kernel)

private theorem receipts179_54 : Batch panel179 plan179.1 54 56 :=
  batch (by decide +kernel)

private theorem receipts179_56 : Batch panel179 plan179.1 56 58 :=
  batch (by decide +kernel)

private theorem receipts179_58 : Batch panel179 plan179.1 58 60 :=
  batch (by decide +kernel)

private theorem receipts179_60 : Batch panel179 plan179.1 60 62 :=
  batch (by decide +kernel)

private theorem receipts179_62 : Batch panel179 plan179.1 62 64 :=
  batch (by decide +kernel)

private theorem receipts179_64 : Batch panel179 plan179.1 64 66 :=
  batch (by decide +kernel)

private theorem receipts179_66 : Batch panel179 plan179.1 66 68 :=
  batch (by decide +kernel)

private theorem receipts179_68 : Batch panel179 plan179.1 68 70 :=
  batch (by decide +kernel)

private theorem receipts179_70 : Batch panel179 plan179.1 70 72 :=
  batch (by decide +kernel)

private theorem receipts179_72 : Batch panel179 plan179.1 72 74 :=
  batch (by decide +kernel)

private theorem receipts179_74 : Batch panel179 plan179.1 74 76 :=
  batch (by decide +kernel)

private theorem receipts179_76 : Batch panel179 plan179.1 76 78 :=
  batch (by decide +kernel)

private theorem receipts179_78 : Batch panel179 plan179.1 78 80 :=
  batch (by decide +kernel)

private theorem receipts179_80 : Batch panel179 plan179.1 80 82 :=
  batch (by decide +kernel)

private theorem receipts179_82 : Batch panel179 plan179.1 82 84 :=
  batch (by decide +kernel)

private theorem receipts179_84 : Batch panel179 plan179.1 84 86 :=
  batch (by decide +kernel)

private theorem receipts179_86 : Batch panel179 plan179.1 86 88 :=
  batch (by decide +kernel)

private theorem receipts179_88 : Batch panel179 plan179.1 88 90 :=
  batch (by decide +kernel)

private theorem receipts179_90 : Batch panel179 plan179.1 90 92 :=
  batch (by decide +kernel)

private theorem receipts179_92 : Batch panel179 plan179.1 92 94 :=
  batch (by decide +kernel)

private theorem receipts179_94 : Batch panel179 plan179.1 94 96 :=
  batch (by decide +kernel)

private theorem receipts179_96 : Batch panel179 plan179.1 96 98 :=
  batch (by decide +kernel)

private theorem receipts179_98 : Batch panel179 plan179.1 98 100 :=
  batch (by decide +kernel)

private theorem receipts179_100 : Batch panel179 plan179.1 100 102 :=
  batch (by decide +kernel)

private theorem receipts179_102 : Batch panel179 plan179.1 102 104 :=
  batch (by decide +kernel)

private theorem receipts179_104 : Batch panel179 plan179.1 104 106 :=
  batch (by decide +kernel)

private theorem receipts179_106 : Batch panel179 plan179.1 106 108 :=
  batch (by decide +kernel)

private theorem receipts179_108 : Batch panel179 plan179.1 108 110 :=
  batch (by decide +kernel)

private theorem receipts179_110 : Batch panel179 plan179.1 110 112 :=
  batch (by decide +kernel)

private theorem receipts179_112 : Batch panel179 plan179.1 112 113 :=
  batch (by decide +kernel)

theorem paid179 : Paid panel179 plan179.1 := by
  have v1 := receipts179_0.join receipts179_2
  have v2 := v1.join receipts179_4
  have v3 := v2.join receipts179_6
  have v4 := v3.join receipts179_8
  have v5 := v4.join receipts179_10
  have v6 := v5.join receipts179_12
  have v7 := v6.join receipts179_14
  have v8 := v7.join receipts179_16
  have v9 := v8.join receipts179_18
  have v10 := v9.join receipts179_20
  have v11 := v10.join receipts179_22
  have v12 := v11.join receipts179_24
  have v13 := v12.join receipts179_26
  have v14 := v13.join receipts179_28
  have v15 := v14.join receipts179_30
  have v16 := v15.join receipts179_32
  have v17 := v16.join receipts179_34
  have v18 := v17.join receipts179_36
  have v19 := v18.join receipts179_38
  have v20 := v19.join receipts179_40
  have v21 := v20.join receipts179_42
  have v22 := v21.join receipts179_44
  have v23 := v22.join receipts179_46
  have v24 := v23.join receipts179_48
  have v25 := v24.join receipts179_50
  have v26 := v25.join receipts179_52
  have v27 := v26.join receipts179_54
  have v28 := v27.join receipts179_56
  have v29 := v28.join receipts179_58
  have v30 := v29.join receipts179_60
  have v31 := v30.join receipts179_62
  have v32 := v31.join receipts179_64
  have v33 := v32.join receipts179_66
  have v34 := v33.join receipts179_68
  have v35 := v34.join receipts179_70
  have v36 := v35.join receipts179_72
  have v37 := v36.join receipts179_74
  have v38 := v37.join receipts179_76
  have v39 := v38.join receipts179_78
  have v40 := v39.join receipts179_80
  have v41 := v40.join receipts179_82
  have v42 := v41.join receipts179_84
  have v43 := v42.join receipts179_86
  have v44 := v43.join receipts179_88
  have v45 := v44.join receipts179_90
  have v46 := v45.join receipts179_92
  have v47 := v46.join receipts179_94
  have v48 := v47.join receipts179_96
  have v49 := v48.join receipts179_98
  have v50 := v49.join receipts179_100
  have v51 := v50.join receipts179_102
  have v52 := v51.join receipts179_104
  have v53 := v52.join receipts179_106
  have v54 := v53.join receipts179_108
  have v55 := v54.join receipts179_110
  have v56 := v55.join receipts179_112
  exact paid v56 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
