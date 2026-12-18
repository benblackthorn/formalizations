module

public import ConductorDescent.Applications.QuarterPlan103

/-!
# Quarter comparison 104, intervals 1 through 3

The ordered test here covers 25495 records and marks 237.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section103_0 :
    Region panel103 plan103.1 0 218109480684 8498 :=
  checked_empty (bank plan103 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section103_1 :
    Region panel103 plan103.1 218109480684 428337969592 8499 :=
  checked_empty (bank plan103 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section103_2 :
    Region panel103 plan103.1 428337969592 637300911956 8498 :=
  checked_empty (bank plan103 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
