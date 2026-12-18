module

public import ConductorDescent.Applications.QuarterPart179Block05

/-!
# Quarter comparison 180, intervals 10 through 11

The ordered test here covers 16978 records and marks 128.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_9 :
    Region panel179 plan179.1 247136614672 280376295172 8496 :=
  checked_empty (bank plan179 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_10 :
    Region panel179 plan179.1 280376295172 314686163648 8482 :=
  checked_empty (bank plan179 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
