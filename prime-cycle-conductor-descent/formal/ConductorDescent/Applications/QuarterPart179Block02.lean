module

public import ConductorDescent.Applications.QuarterPart179Block01

/-!
# Quarter comparison 180, intervals 3 through 4

The ordered test here covers 14910 records and marks 106.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_2 :
    Region panel179 plan179.1 67780215440 100651736436 8496 :=
  checked_empty (bank plan179 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_3 :
    Region panel179 plan179.1 100651736436 125280989628 6414 :=
  checked_empty (bank plan179 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
