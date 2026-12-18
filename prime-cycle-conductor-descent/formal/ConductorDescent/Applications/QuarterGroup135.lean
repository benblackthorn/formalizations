module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 136 through 140

The receipts for 14 parents give 45119 records in all.
The real comparison retains 10 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 136. -/
@[expose]
noncomputable def panel135 : Group := groups6.getD 17 ([],[])

/-- Suggested receipts and ordered entries for comparison 136. -/
noncomputable def plan135 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 17 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts135_0 : Batch panel135 plan135.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts135_2 : Batch panel135 plan135.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts135_4 : Batch panel135 plan135.1 4 6 :=
  batch (by decide +kernel)

theorem paid135 : Paid panel135 plan135.1 := by
  have v1 := receipts135_0.join receipts135_2
  have v2 := v1.join receipts135_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section135_0 :
    Region panel135 plan135.1 0 819756586408 14996 :=
  checked_empty (bank plan135 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section135_1 :
    Region panel135 plan135.1 819756586408 1099511627775 4937 :=
  checked_empty (bank plan135 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut135 : Shut panel135 := by
  have s1 := Scalar.Cover.join section135_0 section135_1 (by decide) (by decide)
  exact finish paid135 s1 (by decide +kernel)

/-- The two sides in comparison 137. -/
@[expose]
noncomputable def panel136 : Group := groups6.getD 18 ([],[])

/-- Suggested receipts and ordered entries for comparison 137. -/
noncomputable def plan136 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 18 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts136_0 : Batch panel136 plan136.1 0 2 :=
  batch (by decide +kernel)

theorem paid136 : Paid panel136 plan136.1 := by
  exact paid receipts136_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section136_0 :
    Region panel136 plan136.1 0 1099511627775 5817 :=
  checked_empty (bank plan136 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut136 : Shut panel136 :=
  finish paid136 section136_0 (by decide +kernel)

/-- The two sides in comparison 138. -/
@[expose]
noncomputable def panel137 : Group := groups6.getD 19 ([],[])

/-- Suggested receipts and ordered entries for comparison 138. -/
noncomputable def plan137 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 19 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts137_0 : Batch panel137 plan137.1 0 2 :=
  batch (by decide +kernel)

theorem paid137 : Paid panel137 plan137.1 := by
  exact paid receipts137_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section137_0 :
    Region panel137 plan137.1 0 1099511627775 6466 :=
  checked_empty (bank plan137 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut137 : Shut panel137 :=
  finish paid137 section137_0 (by decide +kernel)

/-- The two sides in comparison 139. -/
@[expose]
noncomputable def panel138 : Group := groups6.getD 20 ([],[])

/-- Suggested receipts and ordered entries for comparison 139. -/
noncomputable def plan138 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 20 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts138_0 : Batch panel138 plan138.1 0 2 :=
  batch (by decide +kernel)

theorem paid138 : Paid panel138 plan138.1 := by
  exact paid receipts138_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section138_0 :
    Region panel138 plan138.1 0 1099511627775 6532 :=
  checked_empty (bank plan138 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut138 : Shut panel138 :=
  finish paid138 section138_0 (by decide +kernel)

/-- The two sides in comparison 140. -/
@[expose]
noncomputable def panel139 : Group := groups6.getD 21 ([],[])

/-- Suggested receipts and ordered entries for comparison 140. -/
noncomputable def plan139 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 21 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts139_0 : Batch panel139 plan139.1 0 2 :=
  batch (by decide +kernel)

theorem paid139 : Paid panel139 plan139.1 := by
  exact paid receipts139_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section139_0 :
    Region panel139 plan139.1 0 1099511627775 6371 :=
  checked_empty (bank plan139 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut139 : Shut panel139 :=
  finish paid139 section139_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
