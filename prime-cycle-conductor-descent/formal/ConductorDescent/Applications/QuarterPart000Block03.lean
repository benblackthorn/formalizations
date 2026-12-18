module

public import ConductorDescent.Applications.QuarterPart000Block02

/-!
# Quarter comparison 1, intervals 9 through 12

The ordered test here covers 1379 records and marks 387.
The disjointness tests for eight columns exclude the 16 requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem settled0_8 : Settled panel0 (bank plan0 8).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section0_8 :
    Region panel0 plan0.1 531163064228 565382145132 235 :=
  checked (bank plan0 8) (by decide +kernel) (by decide +kernel) settled0_8

theorem section0_9 :
    Region panel0 plan0.1 565382145132 615533455404 239 :=
  checked_empty (bank plan0 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section0_10 :
    Region panel0 plan0.1 615533455404 689249294916 503 :=
  checked_empty (bank plan0 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section0_11 :
    Region panel0 plan0.1 689249294916 759741135500 402 :=
  checked_empty (bank plan0 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
