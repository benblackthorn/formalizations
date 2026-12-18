module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 145 through 146

The receipts for 12 parents give 38304 records in all.
The real comparison retains 7 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 145. -/
@[expose]
noncomputable def panel144 : Group := groups6.getD 26 ([],[])

/-- Suggested receipts and ordered entries for comparison 145. -/
noncomputable def plan144 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 26 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts144_0 : Batch panel144 plan144.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts144_2 : Batch panel144 plan144.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts144_4 : Batch panel144 plan144.1 4 6 :=
  batch (by decide +kernel)

theorem paid144 : Paid panel144 plan144.1 := by
  have v1 := receipts144_0.join receipts144_2
  have v2 := v1.join receipts144_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section144_0 :
    Region panel144 plan144.1 0 857429276288 15000 :=
  checked_empty (bank plan144 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section144_1 :
    Region panel144 plan144.1 857429276288 1099511627775 4347 :=
  checked_empty (bank plan144 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut144 : Shut panel144 := by
  have s1 := Scalar.Cover.join section144_0 section144_1 (by decide) (by decide)
  exact finish paid144 s1 (by decide +kernel)

/-- The two sides in comparison 146. -/
@[expose]
noncomputable def panel145 : Group := groups6.getD 27 ([],[])

/-- Suggested receipts and ordered entries for comparison 146. -/
noncomputable def plan145 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups6).getD 27 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts145_0 : Batch panel145 plan145.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts145_2 : Batch panel145 plan145.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts145_4 : Batch panel145 plan145.1 4 6 :=
  batch (by decide +kernel)

theorem paid145 : Paid panel145 plan145.1 := by
  have v1 := receipts145_0.join receipts145_2
  have v2 := v1.join receipts145_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section145_0 :
    Region panel145 plan145.1 0 868996989586 15000 :=
  checked_empty (bank plan145 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section145_1 :
    Region panel145 plan145.1 868996989586 1099511627775 3957 :=
  checked_empty (bank plan145 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut145 : Shut panel145 := by
  have s1 := Scalar.Cover.join section145_0 section145_1 (by decide) (by decide)
  exact finish paid145 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
