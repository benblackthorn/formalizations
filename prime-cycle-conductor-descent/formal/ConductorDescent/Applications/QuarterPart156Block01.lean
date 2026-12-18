module

public import ConductorDescent.Applications.QuarterPlan156

/-!
# Quarter comparison 157, intervals 1 through 4

The ordered test here covers 33998 records and marks 35.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section156_0 :
    Region panel156 plan156.1 0 138217497900 8500 :=
  checked_empty (bank plan156 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section156_1 :
    Region panel156 plan156.1 138217497900 276888586576 8500 :=
  checked_empty (bank plan156 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section156_2 :
    Region panel156 plan156.1 276888586576 414923380112 8500 :=
  checked_empty (bank plan156 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section156_3 :
    Region panel156 plan156.1 414923380112 552440065536 8498 :=
  checked_empty (bank plan156 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
