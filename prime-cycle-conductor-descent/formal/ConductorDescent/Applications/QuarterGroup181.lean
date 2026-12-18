module

public import ConductorDescent.Applications.QuarterPlan181
import ConductorDescent.Applications.EighthRequests

/-!
# Quarter comparison 182, intervals 1 through 5

The ordered test here covers 37234 records and marks 28.
The disjointness tests for eight columns exclude the 48 requests.
Joining the intervals accounts for all 37234 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section181_0 :
    Region panel181 plan181.1 0 238397048132 8500 :=
  checked_empty (bank plan181 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section181_1 :
    Region panel181 plan181.1 238397048132 496625676036 8500 :=
  checked_empty (bank plan181 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem settled181_2 : Settled panel181 (bank plan181 2).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section181_2 :
    Region panel181 plan181.1 496625676036 747662558384 8497 :=
  checked (bank plan181 2) (by decide +kernel) (by decide +kernel) settled181_2

theorem section181_3 :
    Region panel181 plan181.1 747662558384 1002646912340 8500 :=
  checked_empty (bank plan181 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section181_4 :
    Region panel181 plan181.1 1002646912340 1099511627775 3237 :=
  checked_empty (bank plan181 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut181 : Shut panel181 := by
  have s1 := Scalar.Cover.join section181_0 section181_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section181_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section181_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section181_4 (by decide) (by decide)
  exact finish paid181 s4 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
