module

public import ConductorDescent.Applications.QuarterPart000Block01

/-!
# Quarter comparison 1, intervals 5 through 8

The ordered test here covers 1619 records and marks 414.
The disjointness tests for eight columns exclude the 176 requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section0_4 :
    Region panel0 plan0.1 256895824748 328844780364 411 :=
  checked_empty (bank plan0 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section0_5 :
    Region panel0 plan0.1 328844780364 362500563380 255 :=
  checked_empty (bank plan0 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem settled0_6 : Settled panel0 (bank plan0 6).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section0_6 :
    Region panel0 plan0.1 362500563380 443876603452 467 :=
  checked (bank plan0 6) (by decide +kernel) (by decide +kernel) settled0_6

theorem settled0_7 : Settled panel0 (bank plan0 7).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section0_7 :
    Region panel0 plan0.1 443876603452 531163064228 486 :=
  checked (bank plan0 7) (by decide +kernel) (by decide +kernel) settled0_7

end ConductorDescent.Pentagon.Quarter
