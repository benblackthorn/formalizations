module

public import ConductorDescent.Applications.PanelOffer

/-!
# Pairing the reports from intervals 7 and 8

For each interval test all pairs of reports. The surviving
comparisons are given as two lists of possible parents.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Parity

/-- Comparisons retained from 165 parity reports. -/
@[expose]
noncomputable def groups6 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 6 []))

theorem covered6 : Covers 37383695193053 39788396532222 (reports.getD 6 []) groups6 :=
  covered groups6 (by decide +kernel)

/-- Comparisons retained from 153 parity reports. -/
@[expose]
noncomputable def groups7 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 7 []))

theorem covered7 : Covers 39788396532222 58343387304160 (reports.getD 7 []) groups7 :=
  covered groups7 (by decide +kernel)

end ConductorDescent.Pentagon.Panels
