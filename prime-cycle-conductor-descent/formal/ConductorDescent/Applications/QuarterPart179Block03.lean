module

public import ConductorDescent.Applications.QuarterPart179Block02

/-!
# Quarter comparison 180, intervals 5 through 6

The ordered test here covers 13539 records and marks 77.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_4 :
    Region panel179 plan179.1 125280989628 159430289656 8498 :=
  checked_empty (bank plan179 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_5 :
    Region panel179 plan179.1 159430289656 179553254996 5041 :=
  checked_empty (bank plan179 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
