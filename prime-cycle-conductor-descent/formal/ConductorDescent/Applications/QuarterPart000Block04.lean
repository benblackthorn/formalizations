module

public import ConductorDescent.Applications.QuarterPart000Block03

/-!
# Quarter comparison 1, intervals 13 through 15

The ordered test here covers 1029 records and marks 297.
The disjointness tests for eight columns exclude the 16 requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section0_12 :
    Region panel0 plan0.1 759741135500 817107919460 287 :=
  checked_empty (bank plan0 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section0_13 :
    Region panel0 plan0.1 817107919460 880301218220 433 :=
  checked_empty (bank plan0 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem settled0_14 : Settled panel0 (bank plan0 14).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section0_14 :
    Region panel0 plan0.1 880301218220 926891775652 309 :=
  checked (bank plan0 14) (by decide +kernel) (by decide +kernel) settled0_14

end ConductorDescent.Pentagon.Quarter
