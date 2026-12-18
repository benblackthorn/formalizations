module

public import ConductorDescent.Applications.QuarterPart001Block01

/-!
# Quarter comparison 2, intervals 5 through 8

The ordered test here covers 29625 records and marks 109.
No further comparison at eight columns is needed.
Joining the intervals accounts for all 63623 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section1_4 :
    Region panel1 plan1.1 585626101364 735701800700 8500 :=
  checked_empty (bank plan1 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section1_5 :
    Region panel1 plan1.1 735701800700 884739531128 8500 :=
  checked_empty (bank plan1 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section1_6 :
    Region panel1 plan1.1 884739531128 1031351025048 8500 :=
  checked_empty (bank plan1 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section1_7 :
    Region panel1 plan1.1 1031351025048 1099511627775 4125 :=
  checked_empty (bank plan1 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut1 : Shut panel1 := by
  have s1 := Scalar.Cover.join section1_0 section1_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section1_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section1_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section1_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section1_5 (by decide) (by decide)
  have s6 := Scalar.Cover.join s5 section1_6 (by decide) (by decide)
  have s7 := Scalar.Cover.join s6 section1_7 (by decide) (by decide)
  exact finish paid1 s7 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
