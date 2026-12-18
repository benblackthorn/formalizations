module

public import ConductorDescent.Applications.PanelOffer

/-!
# Pairing the reports from intervals 11 and 12

For each interval test all pairs of reports. The surviving
comparisons are given as two lists of possible parents.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Parity

/-- Comparisons retained from 160 parity reports. -/
@[expose]
noncomputable def groups10 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 10 []))

theorem covered10 : Covers 76965813944320 95657511616512 (reports.getD 10 []) groups10 :=
  covered groups10 (by decide +kernel)

/-- Comparisons retained from 164 parity reports. -/
@[expose]
noncomputable def groups11 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 11 []))

theorem covered11 : Covers 95657511616512 112150186033152 (reports.getD 11 []) groups11 :=
  covered groups11 (by decide +kernel)

end ConductorDescent.Pentagon.Panels
