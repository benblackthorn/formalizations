module

public import ConductorDescent.Applications.QuarterPlan165

/-!
# Quarter comparison 166, intervals 1 through 4

The ordered test here covers 34000 records and marks 136.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section165_0 :
    Region panel165 plan165.1 0 143594649148 8500 :=
  checked_empty (bank plan165 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section165_1 :
    Region panel165 plan165.1 143594649148 293352976000 8500 :=
  checked_empty (bank plan165 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section165_2 :
    Region panel165 plan165.1 293352976000 444462260260 8500 :=
  checked_empty (bank plan165 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section165_3 :
    Region panel165 plan165.1 444462260260 588890761852 8500 :=
  checked_empty (bank plan165 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
