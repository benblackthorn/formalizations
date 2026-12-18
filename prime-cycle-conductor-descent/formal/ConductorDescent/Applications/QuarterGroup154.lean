module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparison 155

The receipts for 6 parents give 19173 records in all.
The real comparison retains 2 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 155. -/
@[expose]
noncomputable def panel154 : Group := groups7.getD 0 ([],[])

/-- Suggested receipts and ordered entries for comparison 155. -/
noncomputable def plan154 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 0 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts154_0 : Batch panel154 plan154.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts154_2 : Batch panel154 plan154.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts154_4 : Batch panel154 plan154.1 4 6 :=
  batch (by decide +kernel)

theorem paid154 : Paid panel154 plan154.1 := by
  have v1 := receipts154_0.join receipts154_2
  have v2 := v1.join receipts154_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section154_0 :
    Region panel154 plan154.1 0 862467755684 15000 :=
  checked_empty (bank plan154 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section154_1 :
    Region panel154 plan154.1 862467755684 1099511627775 4173 :=
  checked_empty (bank plan154 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut154 : Shut panel154 := by
  have s1 := Scalar.Cover.join section154_0 section154_1 (by decide) (by decide)
  exact finish paid154 s1 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
