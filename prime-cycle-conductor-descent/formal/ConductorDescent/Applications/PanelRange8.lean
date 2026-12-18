module

public import ConductorDescent.Applications.PanelOffer

/-!
# Pairing the reports from intervals 9 and 10

For each interval test all pairs of reports. The surviving
comparisons are given as two lists of possible parents.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Parity

/-- Comparisons retained from 126 parity reports. -/
@[expose]
noncomputable def groups8 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 8 []))

theorem covered8 : Covers 58343387304160 67070444244738 (reports.getD 8 []) groups8 :=
  covered groups8 (by decide +kernel)

/-- Comparisons retained from 117 parity reports. -/
@[expose]
noncomputable def groups9 : List Group :=
  eval% ((delta% offer) (dsimp% only [reports, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] reports.getD 9 []))

theorem covered9 : Covers 67070444244738 76965813944320 (reports.getD 9 []) groups9 :=
  covered groups9 (by decide +kernel)

end ConductorDescent.Pentagon.Panels
