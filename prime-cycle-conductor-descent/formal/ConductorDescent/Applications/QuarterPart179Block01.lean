module

public import ConductorDescent.Applications.QuarterPlan179

/-!
# Quarter comparison 180, intervals 1 through 2

The ordered test here covers 16996 records and marks 84.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_0 :
    Region panel179 plan179.1 0 34557575620 8500 :=
  checked_empty (bank plan179 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_1 :
    Region panel179 plan179.1 34557575620 67780215440 8496 :=
  checked_empty (bank plan179 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
