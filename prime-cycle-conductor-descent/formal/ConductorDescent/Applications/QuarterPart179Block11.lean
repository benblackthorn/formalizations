module

public import ConductorDescent.Applications.QuarterPart179Block10

/-!
# Quarter comparison 180, intervals 20 through 21

The ordered test here covers 1234 records and marks 129.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_19 :
    Region panel179 plan179.1 543103997632 547536604108 1105 :=
  checked_empty (bank plan179 19) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_20 :
    Region panel179 plan179.1 547536604108 547549662724 129 :=
  checked_empty (bank plan179 20) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
