module

public import ConductorDescent.Applications.QuarterPart179Block15

/-!
# Quarter comparison 180, intervals 30 through 32

The ordered test here covers 24072 records and marks 90.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_29 :
    Region panel179 plan179.1 814331462060 848358376192 8492 :=
  checked_empty (bank plan179 29) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_30 :
    Region panel179 plan179.1 848358376192 881270301428 8491 :=
  checked_empty (bank plan179 30) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_31 :
    Region panel179 plan179.1 881270301428 911081533660 7089 :=
  checked_empty (bank plan179 31) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
