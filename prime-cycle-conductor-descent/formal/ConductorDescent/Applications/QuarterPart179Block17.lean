module

public import ConductorDescent.Applications.QuarterPart179Block16

/-!
# Quarter comparison 180, interval 33

The ordered test here covers 235 records and marks 235.
The disjointness tests for eight columns exclude the 20 requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem settled179_32 : Settled panel179 (bank plan179 32).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section179_32 :
    Region panel179 plan179.1 911081533660 911088003700 235 :=
  checked (bank plan179 32) (by decide +kernel) (by decide +kernel) settled179_32

end ConductorDescent.Pentagon.Quarter
