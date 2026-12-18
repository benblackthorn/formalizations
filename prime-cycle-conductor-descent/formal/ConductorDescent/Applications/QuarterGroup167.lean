module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange8

/-!
# Quarter comparisons 168 through 170

The receipts for 9 parents give 33993 records in all.
The real comparison retains 2 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 168. -/
@[expose]
noncomputable def panel167 : Group := groups9.getD 1 ([],[])

/-- Suggested receipts and ordered entries for comparison 168. -/
noncomputable def plan167 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups9).getD 1 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts167_0 : Batch panel167 plan167.1 0 2 :=
  batch (by decide +kernel)

theorem paid167 : Paid panel167 plan167.1 := by
  exact paid receipts167_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section167_0 :
    Region panel167 plan167.1 0 1099511627775 8754 :=
  checked_empty (bank plan167 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut167 : Shut panel167 :=
  finish paid167 section167_0 (by decide +kernel)

/-- The two sides in comparison 169. -/
@[expose]
noncomputable def panel168 : Group := groups9.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 169. -/
noncomputable def plan168 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups9).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts168_0 : Batch panel168 plan168.1 0 2 :=
  batch (by decide +kernel)

theorem paid168 : Paid panel168 plan168.1 := by
  exact paid receipts168_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section168_0 :
    Region panel168 plan168.1 0 1099511627775 5968 :=
  checked_empty (bank plan168 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut168 : Shut panel168 :=
  finish paid168 section168_0 (by decide +kernel)

/-- The two sides in comparison 170. -/
@[expose]
noncomputable def panel169 : Group := groups9.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 170. -/
noncomputable def plan169 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups9).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts169_0 : Batch panel169 plan169.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts169_2 : Batch panel169 plan169.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts169_4 : Batch panel169 plan169.1 4 5 :=
  batch (by decide +kernel)

theorem paid169 : Paid panel169 plan169.1 := by
  have v1 := receipts169_0.join receipts169_2
  have v2 := v1.join receipts169_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section169_0 :
    Region panel169 plan169.1 0 854444139684 15000 :=
  checked_empty (bank plan169 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section169_1 :
    Region panel169 plan169.1 854444139684 1099511627775 4271 :=
  checked_empty (bank plan169 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut169 : Shut panel169 := by
  have s1 := Scalar.Cover.join section169_0 section169_1 (by decide) (by decide)
  exact finish paid169 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
