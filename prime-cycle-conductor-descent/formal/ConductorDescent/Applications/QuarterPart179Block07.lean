module

public import ConductorDescent.Applications.QuarterPart179Block06

/-!
# Quarter comparison 180, intervals 12 through 13

The ordered test here covers 16999 records and marks 21.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_11 :
    Region panel179 plan179.1 314686163648 347135962332 8499 :=
  checked_empty (bank plan179 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_12 :
    Region panel179 plan179.1 347135962332 382625590592 8500 :=
  checked_empty (bank plan179 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
