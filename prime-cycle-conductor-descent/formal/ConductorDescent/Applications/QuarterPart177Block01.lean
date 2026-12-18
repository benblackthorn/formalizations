module

public import ConductorDescent.Applications.QuarterPlan177

/-!
# Quarter comparison 178, intervals 1 through 4

The ordered test here covers 33989 records and marks 0.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section177_0 :
    Region panel177 plan177.1 0 57818650080 8499 :=
  checked_empty (bank plan177 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_1 :
    Region panel177 plan177.1 57818650080 116568846996 8492 :=
  checked_empty (bank plan177 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_2 :
    Region panel177 plan177.1 116568846996 176290447312 8500 :=
  checked_empty (bank plan177 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_3 :
    Region panel177 plan177.1 176290447312 233602465104 8498 :=
  checked_empty (bank plan177 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
