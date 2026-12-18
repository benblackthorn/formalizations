module

public import ConductorDescent.Applications.QuarterPlan166

/-!
# Quarter comparison 167, intervals 1 through 4

The ordered test here covers 34000 records and marks 109.
No further comparison at eight columns is needed.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section166_0 :
    Region panel166 plan166.1 0 144551085716 8500 :=
  checked_empty (bank plan166 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section166_1 :
    Region panel166 plan166.1 144551085716 291728894608 8500 :=
  checked_empty (bank plan166 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section166_2 :
    Region panel166 plan166.1 291728894608 443108845516 8500 :=
  checked_empty (bank plan166 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section166_3 :
    Region panel166 plan166.1 443108845516 590465931060 8500 :=
  checked_empty (bank plan166 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
