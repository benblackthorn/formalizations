module

public import ConductorDescent.Applications.QuarterPart177Block02

/-!
# Quarter comparison 178, intervals 9 through 12

The ordered test here covers 33975 records and marks 0.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section177_8 :
    Region panel177 plan177.1 458586769964 518516785136 8500 :=
  checked_empty (bank plan177 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_9 :
    Region panel177 plan177.1 518516785136 576044988508 8497 :=
  checked_empty (bank plan177 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_10 :
    Region panel177 plan177.1 576044988508 629384855856 8493 :=
  checked_empty (bank plan177 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_11 :
    Region panel177 plan177.1 629384855856 688600292636 8485 :=
  checked_empty (bank plan177 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
