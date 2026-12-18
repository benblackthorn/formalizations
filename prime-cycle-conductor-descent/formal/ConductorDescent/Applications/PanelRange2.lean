module

public import ConductorDescent.Applications.PanelOffer

/-!
# Pairing the reports from intervals 3 and 4

For each interval test all pairs of reports. The surviving
comparisons are given as two lists of possible parents.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Parity

/-- Comparisons retained from 165 parity reports. -/
@[expose]
noncomputable def groups2 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 2 []))

theorem covered2 : Covers 3298569158914 8804750263044 (reports.getD 2 []) groups2 :=
  covered groups2 (by decide +kernel)

/-- Comparisons retained from 162 parity reports. -/
@[expose]
noncomputable def groups3 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 3 []))

theorem covered3 : Covers 8804750263044 20964041474558 (reports.getD 3 []) groups3 :=
  covered groups3 (by decide +kernel)

end ConductorDescent.Pentagon.Panels
