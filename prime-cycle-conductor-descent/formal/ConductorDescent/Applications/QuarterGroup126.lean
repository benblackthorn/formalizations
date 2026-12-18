module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 127 through 129

The receipts for 14 parents give 44140 records in all.
The real comparison retains 6 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 127. -/
@[expose]
noncomputable def panel126 : Group := groups6.getD 8 ([],[])

/-- Suggested receipts and ordered entries for comparison 127. -/
noncomputable def plan126 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 8 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts126_0 : Batch panel126 plan126.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts126_2 : Batch panel126 plan126.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts126_4 : Batch panel126 plan126.1 4 6 :=
  batch (by decide +kernel)

theorem paid126 : Paid panel126 plan126.1 := by
  have v1 := receipts126_0.join receipts126_2
  have v2 := v1.join receipts126_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section126_0 :
    Region panel126 plan126.1 0 865136621130 14998 :=
  checked_empty (bank plan126 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section126_1 :
    Region panel126 plan126.1 865136621130 1099511627775 4193 :=
  checked_empty (bank plan126 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut126 : Shut panel126 := by
  have s1 := Scalar.Cover.join section126_0 section126_1 (by decide) (by decide)
  exact finish paid126 s1 (by decide +kernel)

/-- The two sides in comparison 128. -/
@[expose]
noncomputable def panel127 : Group := groups6.getD 9 ([],[])

/-- Suggested receipts and ordered entries for comparison 128. -/
noncomputable def plan127 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 9 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts127_0 : Batch panel127 plan127.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts127_2 : Batch panel127 plan127.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts127_4 : Batch panel127 plan127.1 4 6 :=
  batch (by decide +kernel)

theorem paid127 : Paid panel127 plan127.1 := by
  have v1 := receipts127_0.join receipts127_2
  have v2 := v1.join receipts127_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section127_0 :
    Region panel127 plan127.1 0 872823222772 15000 :=
  checked_empty (bank plan127 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section127_1 :
    Region panel127 plan127.1 872823222772 1099511627775 3945 :=
  checked_empty (bank plan127 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut127 : Shut panel127 := by
  have s1 := Scalar.Cover.join section127_0 section127_1 (by decide) (by decide)
  exact finish paid127 s1 (by decide +kernel)

/-- The two sides in comparison 129. -/
@[expose]
noncomputable def panel128 : Group := groups6.getD 10 ([],[])

/-- Suggested receipts and ordered entries for comparison 129. -/
noncomputable def plan128 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 10 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts128_0 : Batch panel128 plan128.1 0 2 :=
  batch (by decide +kernel)

theorem paid128 : Paid panel128 plan128.1 := by
  exact paid receipts128_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section128_0 :
    Region panel128 plan128.1 0 1099511627775 6004 :=
  checked_empty (bank plan128 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut128 : Shut panel128 :=
  finish paid128 section128_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
