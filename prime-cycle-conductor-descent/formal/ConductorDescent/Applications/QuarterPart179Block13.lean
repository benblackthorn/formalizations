module

public import ConductorDescent.Applications.QuarterPart179Block12

/-!
# Quarter comparison 180, intervals 24 through 25

The ordered test here covers 16979 records and marks 109.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_23 :
    Region panel179 plan179.1 613288308040 645656922952 8498 :=
  checked_empty (bank plan179 23) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_24 :
    Region panel179 plan179.1 645656922952 679259812124 8481 :=
  checked_empty (bank plan179 24) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
