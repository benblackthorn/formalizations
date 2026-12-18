module

public import ConductorDescent.Applications.PanelOffer

/-!
# Pairing the reports from intervals 13 and 14

For each interval test all pairs of reports. The surviving
comparisons are given as two lists of possible parents.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Parity

/-- Comparisons retained from 158 parity reports. -/
@[expose]
noncomputable def groups12 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 12 []))

theorem covered12 : Covers 112150186033152 115448720916480 (reports.getD 12 []) groups12 :=
  covered groups12 (by decide +kernel)

/-- Comparisons retained from 88 parity reports. -/
@[expose]
noncomputable def groups13 : List Group :=
  offer (reports.getD 13 [])

theorem covered13 : Covers 115448720916480 158329674399744 (reports.getD 13 []) groups13 :=
  covered groups13 (by decide +kernel)

end ConductorDescent.Pentagon.Panels
