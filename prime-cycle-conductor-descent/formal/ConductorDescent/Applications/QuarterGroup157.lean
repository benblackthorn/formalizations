module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange6

/-!
# Quarter comparisons 158 through 162

The receipts for 15 parents give 44825 records in all.
The real comparison retains 12 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 158. -/
@[expose]
noncomputable def panel157 : Group := groups7.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 158. -/
noncomputable def plan157 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts157_0 : Batch panel157 plan157.1 0 2 :=
  batch (by decide +kernel)

theorem paid157 : Paid panel157 plan157.1 := by
  exact paid receipts157_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section157_0 :
    Region panel157 plan157.1 0 1099511627775 6350 :=
  checked_empty (bank plan157 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut157 : Shut panel157 :=
  finish paid157 section157_0 (by decide +kernel)

/-- The two sides in comparison 159. -/
@[expose]
noncomputable def panel158 : Group := groups7.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 159. -/
noncomputable def plan158 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts158_0 : Batch panel158 plan158.1 0 2 :=
  batch (by decide +kernel)

theorem paid158 : Paid panel158 plan158.1 := by
  exact paid receipts158_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section158_0 :
    Region panel158 plan158.1 0 1099511627775 5659 :=
  checked_empty (bank plan158 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut158 : Shut panel158 :=
  finish paid158 section158_0 (by decide +kernel)

/-- The two sides in comparison 160. -/
@[expose]
noncomputable def panel159 : Group := groups7.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 160. -/
noncomputable def plan159 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts159_0 : Batch panel159 plan159.1 0 2 :=
  batch (by decide +kernel)

theorem paid159 : Paid panel159 plan159.1 := by
  exact paid receipts159_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section159_0 :
    Region panel159 plan159.1 0 1099511627775 6301 :=
  checked_empty (bank plan159 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut159 : Shut panel159 :=
  finish paid159 section159_0 (by decide +kernel)

/-- The two sides in comparison 161. -/
@[expose]
noncomputable def panel160 : Group := groups7.getD 6 ([],[])

/-- Suggested receipts and ordered entries for comparison 161. -/
noncomputable def plan160 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 6 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts160_0 : Batch panel160 plan160.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts160_2 : Batch panel160 plan160.1 2 4 :=
  batch (by decide +kernel)

private theorem receipts160_4 : Batch panel160 plan160.1 4 6 :=
  batch (by decide +kernel)

theorem paid160 : Paid panel160 plan160.1 := by
  have v1 := receipts160_0.join receipts160_2
  have v2 := v1.join receipts160_4
  exact paid v2 (by decide +kernel) (by decide +kernel) (by decide)

theorem section160_0 :
    Region panel160 plan160.1 0 849798733838 15000 :=
  checked_empty (bank plan160 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section160_1 :
    Region panel160 plan160.1 849798733838 1099511627775 4303 :=
  checked_empty (bank plan160 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut160 : Shut panel160 := by
  have s1 := Scalar.Cover.join section160_0 section160_1 (by decide) (by decide)
  exact finish paid160 s1 (by decide +kernel)

/-- The two sides in comparison 162. -/
@[expose]
noncomputable def panel161 : Group := groups7.getD 7 ([],[])

/-- Suggested receipts and ordered entries for comparison 162. -/
noncomputable def plan161 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups7).getD 7 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts161_0 : Batch panel161 plan161.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts161_2 : Batch panel161 plan161.1 2 3 :=
  batch (by decide +kernel)

theorem paid161 : Paid panel161 plan161.1 := by
  have v1 := receipts161_0.join receipts161_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section161_0 :
    Region panel161 plan161.1 0 1099511627775 7212 :=
  checked_empty (bank plan161 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut161 : Shut panel161 :=
  finish paid161 section161_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
