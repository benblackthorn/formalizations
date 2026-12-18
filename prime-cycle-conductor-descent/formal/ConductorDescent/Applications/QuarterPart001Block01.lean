module

public import ConductorDescent.Applications.QuarterPlan001
import ConductorDescent.Applications.EighthRequests

/-!
# Quarter comparison 2, intervals 1 through 4

The ordered test here covers 33998 records and marks 178.
The disjointness tests for eight columns exclude the 2 requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem settled1_0 : Settled panel1 (bank plan1 0).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section1_0 :
    Region panel1 plan1.1 0 148374779740 8500 :=
  checked (bank plan1 0) (by decide +kernel) (by decide +kernel) settled1_0

theorem section1_1 :
    Region panel1 plan1.1 148374779740 293895294392 8498 :=
  checked_empty (bank plan1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section1_2 :
    Region panel1 plan1.1 293895294392 439849834728 8500 :=
  checked_empty (bank plan1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section1_3 :
    Region panel1 plan1.1 439849834728 585626101364 8500 :=
  checked_empty (bank plan1 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
