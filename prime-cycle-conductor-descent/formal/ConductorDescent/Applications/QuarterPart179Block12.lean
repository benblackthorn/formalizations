module

public import ConductorDescent.Applications.QuarterPart179Block11

/-!
# Quarter comparison 180, intervals 22 through 23

The ordered test here covers 16999 records and marks 73.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_21 :
    Region panel179 plan179.1 547549662724 579991021752 8500 :=
  checked_empty (bank plan179 21) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_22 :
    Region panel179 plan179.1 579991021752 613288308040 8499 :=
  checked_empty (bank plan179 22) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
