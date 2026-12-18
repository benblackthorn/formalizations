module

public import ConductorDescent.Applications.PanelOffer

/-!
# Pairing the reports from intervals 1 and 2

For each interval test all pairs of reports. The surviving
comparisons are given as two lists of possible parents.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Parity

/-- Comparisons retained from 165 parity reports. -/
@[expose]
noncomputable def groups0 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 0 []))

theorem covered0 : Covers 0 1163933078256 (reports.getD 0 []) groups0 :=
  covered groups0 (by decide +kernel)

/-- Comparisons retained from 160 parity reports. -/
@[expose]
noncomputable def groups1 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 1 []))

theorem covered1 : Covers 1163933078256 3298569158914 (reports.getD 1 []) groups1 :=
  covered groups1 (by decide +kernel)

end ConductorDescent.Pentagon.Panels
