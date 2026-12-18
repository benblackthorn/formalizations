module

public import ConductorDescent.Applications.QuarterPart177Block01

/-!
# Quarter comparison 178, intervals 5 through 8

The ordered test here covers 33888 records and marks 0.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section177_4 :
    Region panel177 plan177.1 233602465104 290266158816 8500 :=
  checked_empty (bank plan177 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_5 :
    Region panel177 plan177.1 290266158816 343323811092 8389 :=
  checked_empty (bank plan177 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_6 :
    Region panel177 plan177.1 343323811092 399072075192 8500 :=
  checked_empty (bank plan177 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_7 :
    Region panel177 plan177.1 399072075192 458586769964 8499 :=
  checked_empty (bank plan177 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
