module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange12

/-!
# Receipts for comparison 182

The 16 parent receipts bound the comparison by 37234 records.
The comparison is divided into 5 score intervals.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 182. -/
@[expose]
noncomputable def panel181 : Group := groups13.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 182. -/
@[expose]
noncomputable def plan181 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    (((delta% offer) (dsimp% only [Parity.reports, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    Parity.reports.getD 13 [])).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 8500 96)

private theorem receipts181_0 : Batch panel181 plan181.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts181_2 : Batch panel181 plan181.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts181_4 : Batch panel181 plan181.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts181_6 : Batch panel181 plan181.1 6 8 :=
  batch (by decide +kernel)

private theorem receipts181_8 : Batch panel181 plan181.1 8 10 :=
  batch (by decide +kernel)

private theorem receipts181_10 : Batch panel181 plan181.1 10 12 :=
  batch (by decide +kernel)

private theorem receipts181_12 : Batch panel181 plan181.1 12 14 :=
  batch (by decide +kernel)

private theorem receipts181_14 : Batch panel181 plan181.1 14 16 :=
  batch (by decide +kernel)

theorem paid181 : Paid panel181 plan181.1 := by
  have v1 := receipts181_0.join receipts181_2
  have v2 := v1.join receipts181_4
  have v3 := v2.join receipts181_6
  have v4 := v3.join receipts181_8
  have v5 := v4.join receipts181_10
  have v6 := v5.join receipts181_12
  have v7 := v6.join receipts181_14
  exact paid v7 (by decide +kernel) (by decide +kernel) (by decide)

end ConductorDescent.Pentagon.Quarter
