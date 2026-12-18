module

public import ConductorDescent.Applications.QuarterPart179Block09
public import ConductorDescent.Applications.EighthRequests

/-!
# Quarter comparison 180, interval 19

The ordered test here covers 312 records and marks 312.
The disjointness tests for eight columns exclude the 160 requests.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem settled179_18 : Settled panel179 (bank plan179 18).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section179_18 :
    Region panel179 plan179.1 543098184548 543103997632 312 :=
  checked (bank plan179 18) (by decide +kernel) (by decide +kernel) settled179_18

end ConductorDescent.Pentagon.Quarter
