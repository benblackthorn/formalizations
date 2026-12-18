module

public import ConductorDescent.Applications.QuarterPart179Block04

/-!
# Quarter comparison 180, intervals 8 through 9

The ordered test here covers 16931 records and marks 31.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_7 :
    Region panel179 plan179.1 179554208976 213201500748 8500 :=
  checked_empty (bank plan179 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_8 :
    Region panel179 plan179.1 213201500748 247136614672 8431 :=
  checked_empty (bank plan179 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
