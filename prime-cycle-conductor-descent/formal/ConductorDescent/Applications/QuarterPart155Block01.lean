module

public import ConductorDescent.Applications.QuarterPlan155

/-!
# Quarter comparison 156, intervals 1 through 4

The ordered test here covers 33996 records and marks 47.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section155_0 :
    Region panel155 plan155.1 0 141534508612 8500 :=
  checked_empty (bank plan155 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section155_1 :
    Region panel155 plan155.1 141534508612 278227357232 8500 :=
  checked_empty (bank plan155 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section155_2 :
    Region panel155 plan155.1 278227357232 418983363492 8496 :=
  checked_empty (bank plan155 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section155_3 :
    Region panel155 plan155.1 418983363492 554845664008 8500 :=
  checked_empty (bank plan155 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
