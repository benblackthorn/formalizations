module

public import ConductorDescent.Applications.QuarterProposal
public import ConductorDescent.Applications.PanelRange0

/-!
# Quarter comparisons 3 through 9

The receipts for 22 parents give 36967 records in all.
The real comparison retains 56 records. Checking the
inventories and skew terms leaves no requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The two sides in comparison 3. -/
@[expose]
noncomputable def panel2 : Group := groups0.getD 2 ([],[])

/-- Suggested receipts and ordered entries for comparison 3. -/
noncomputable def plan2 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 2 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts2_0 : Batch panel2 plan2.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts2_2 : Batch panel2 plan2.1 2 4 :=
  batch (by decide +kernel)

theorem paid2 : Paid panel2 plan2.1 := by
  have v1 := receipts2_0.join receipts2_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section2_0 :
    Region panel2 plan2.1 0 1099511627775 4660 :=
  checked_empty (bank plan2 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut2 : Shut panel2 := finish paid2 section2_0 (by decide +kernel)

/-- The two sides in comparison 4. -/
@[expose]
noncomputable def panel3 : Group := groups0.getD 3 ([],[])

/-- Suggested receipts and ordered entries for comparison 4. -/
noncomputable def plan3 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 3 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts3_0 : Batch panel3 plan3.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts3_2 : Batch panel3 plan3.1 2 4 :=
  batch (by decide +kernel)

theorem paid3 : Paid panel3 plan3.1 := by
  have v1 := receipts3_0.join receipts3_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section3_0 :
    Region panel3 plan3.1 0 1099511627775 4629 :=
  checked_empty (bank plan3 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut3 : Shut panel3 := finish paid3 section3_0 (by decide +kernel)

/-- The two sides in comparison 5. -/
@[expose]
noncomputable def panel4 : Group := groups0.getD 4 ([],[])

/-- Suggested receipts and ordered entries for comparison 5. -/
noncomputable def plan4 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 4 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts4_0 : Batch panel4 plan4.1 0 2 :=
  batch (by decide +kernel)

theorem paid4 : Paid panel4 plan4.1 := by
  exact paid receipts4_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section4_0 :
    Region panel4 plan4.1 0 1099511627775 7557 :=
  checked_empty (bank plan4 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut4 : Shut panel4 := finish paid4 section4_0 (by decide +kernel)

/-- The two sides in comparison 6. -/
@[expose]
noncomputable def panel5 : Group := groups0.getD 5 ([],[])

/-- Suggested receipts and ordered entries for comparison 6. -/
noncomputable def plan5 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 5 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts5_0 : Batch panel5 plan5.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts5_2 : Batch panel5 plan5.1 2 4 :=
  batch (by decide +kernel)

theorem paid5 : Paid panel5 plan5.1 := by
  have v1 := receipts5_0.join receipts5_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section5_0 :
    Region panel5 plan5.1 0 1099511627775 4619 :=
  checked_empty (bank plan5 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut5 : Shut panel5 := finish paid5 section5_0 (by decide +kernel)

/-- The two sides in comparison 7. -/
@[expose]
noncomputable def panel6 : Group := groups0.getD 6 ([],[])

/-- Suggested receipts and ordered entries for comparison 7. -/
noncomputable def plan6 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 6 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts6_0 : Batch panel6 plan6.1 0 2 :=
  batch (by decide +kernel)

private theorem receipts6_2 : Batch panel6 plan6.1 2 4 :=
  batch (by decide +kernel)

theorem paid6 : Paid panel6 plan6.1 := by
  have v1 := receipts6_0.join receipts6_2
  exact paid v1 (by decide +kernel) (by decide +kernel) (by decide)

theorem section6_0 :
    Region panel6 plan6.1 0 1099511627775 4679 :=
  checked_empty (bank plan6 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut6 : Shut panel6 := finish paid6 section6_0 (by decide +kernel)

/-- The two sides in comparison 8. -/
@[expose]
noncomputable def panel7 : Group := groups0.getD 7 ([],[])

/-- Suggested receipts and ordered entries for comparison 8. -/
noncomputable def plan7 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 7 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts7_0 : Batch panel7 plan7.1 0 2 :=
  batch (by decide +kernel)

theorem paid7 : Paid panel7 plan7.1 := by
  exact paid receipts7_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section7_0 :
    Region panel7 plan7.1 0 1099511627775 5060 :=
  checked_empty (bank plan7 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut7 : Shut panel7 := finish paid7 section7_0 (by decide +kernel)

/-- The two sides in comparison 9. -/
@[expose]
noncomputable def panel8 : Group := groups0.getD 8 ([],[])

/-- Suggested receipts and ordered entries for comparison 9. -/
noncomputable def plan8 : Book × List Bank :=
  eval% ((delta% proposal) (delta% Positive.propose)
    ((delta% groups0).getD 8 ([],[]))
    (delta% patterns) (delta% Positive.patterns) (delta% Positive.tables)
    (delta% Positive.masks) 15000 112)

private theorem receipts8_0 : Batch panel8 plan8.1 0 2 :=
  batch (by decide +kernel)

theorem paid8 : Paid panel8 plan8.1 := by
  exact paid receipts8_0 (by decide +kernel) (by decide +kernel) (by decide)

theorem section8_0 :
    Region panel8 plan8.1 0 1099511627775 5763 :=
  checked_empty (bank plan8 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut8 : Shut panel8 := finish paid8 section8_0 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
