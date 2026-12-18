module

public import ConductorDescent.Applications.QuarterPart166Block01

/-!
# Quarter comparison 167, intervals 5 through 8

The ordered test here covers 29112 records and marks 127.
No further comparison at eight columns is needed.
Joining the intervals accounts for all 63112 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section166_4 :
    Region panel166 plan166.1 590465931060 740641552228 8500 :=
  checked_empty (bank plan166 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section166_5 :
    Region panel166 plan166.1 740641552228 889106555292 8500 :=
  checked_empty (bank plan166 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section166_6 :
    Region panel166 plan166.1 889106555292 1035390374648 8498 :=
  checked_empty (bank plan166 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section166_7 :
    Region panel166 plan166.1 1035390374648 1099511627775 3614 :=
  checked_empty (bank plan166 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut166 : Shut panel166 := by
  have s1 := Scalar.Cover.join section166_0 section166_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section166_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section166_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section166_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section166_5 (by decide) (by decide)
  have s6 := Scalar.Cover.join s5 section166_6 (by decide) (by decide)
  have s7 := Scalar.Cover.join s6 section166_7 (by decide) (by decide)
  exact finish paid166 s7 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
