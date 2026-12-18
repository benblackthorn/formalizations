module

public import ConductorDescent.Applications.PanelOffer

/-!
# Pairing the reports from intervals 5 and 6

For each interval test all pairs of reports. The surviving
comparisons are given as two lists of possible parents.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Parity

/-- Comparisons retained from 117 parity reports. -/
@[expose]
noncomputable def groups4 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 4 []))

theorem covered4 : Covers 20964041474558 32110732836815 (reports.getD 4 []) groups4 :=
  covered groups4 (by decide +kernel)

/-- Comparisons retained from 164 parity reports. -/
@[expose]
noncomputable def groups5 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 5 []))

theorem covered5 : Covers 32110732836815 37383695193053 (reports.getD 5 []) groups5 :=
  covered groups5 (by decide +kernel)

end ConductorDescent.Pentagon.Panels
