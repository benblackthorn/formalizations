module

public import ConductorDescent.Applications.QuarterPart179Block08

/-!
# Quarter comparison 180, intervals 16 through 18

The ordered test here covers 23686 records and marks 106.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_15 :
    Region panel179 plan179.1 450976269892 482351930308 8500 :=
  checked_empty (bank plan179 15) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_16 :
    Region panel179 plan179.1 482351930308 516039885264 8492 :=
  checked_empty (bank plan179 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_17 :
    Region panel179 plan179.1 516039885264 543098184548 6694 :=
  checked_empty (bank plan179 17) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
