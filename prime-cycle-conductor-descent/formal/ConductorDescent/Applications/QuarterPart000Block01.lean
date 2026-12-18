module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0
public import ConductorDescent.Applications.EighthRequests

/-!
# Quarter comparison 1, intervals 1 through 4

The ordered test here covers 1580 records and marks 420.
The disjointness tests for eight columns exclude the 144 requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 1. -/
@[expose]
noncomputable def panel0 : Group := groups0.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 1. -/
@[expose]
noncomputable def plan0 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts0_0 : Batch panel0 plan0.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts0_2 : Batch panel0 plan0.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts0_4 : Batch panel0 plan0.1 4 6 :=
  batch (by decide +kernel)

private theorem receipts0_6 : Batch panel0 plan0.1 6 8 :=
  batch (by decide +kernel)

theorem paid0 : Paid panel0 plan0.1 := by
  have v1 := receipts0_0.join receipts0_2
  have v2 := v1.join receipts0_4
  have v3 := v2.join receipts0_6
  exact paid v3 (by decide +kernel) (by decide +kernel) (by decide)

theorem section0_0 :
    Region panel0 plan0.1 0 37840564188 253 :=
  checked_empty (bank plan0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section0_1 :
    Region panel0 plan0.1 37840564188 118384364052 517 :=
  checked_empty (bank plan0 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem settled0_2 : Settled panel0 (bank plan0 2).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section0_2 :
    Region panel0 plan0.1 118384364052 188876204636 357 :=
  checked (bank plan0 2) (by decide +kernel) (by decide +kernel) settled0_2

theorem settled0_3 : Settled panel0 (bank plan0 3).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section0_3 :
    Region panel0 plan0.1 188876204636 256895824748 453 :=
  checked (bank plan0 3) (by decide +kernel) (by decide +kernel) settled0_3

end ConductorDescent.Pentagon.Quarter
