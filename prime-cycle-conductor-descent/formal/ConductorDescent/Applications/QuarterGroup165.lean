module

public import ConductorDescent.Applications.QuarterPart165Block01

/-!
# Quarter comparison 166, intervals 5 through 8

The ordered test here covers 29407 records and marks 120.
No further comparison at eight columns is needed.
Joining the intervals accounts for all 63407 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section165_4 :
    Region panel165 plan165.1 588890761852 737737012780 8498 :=
  checked_empty (bank plan165 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section165_5 :
    Region panel165 plan165.1 737737012780 885836659956 8500 :=
  checked_empty (bank plan165 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section165_6 :
    Region panel165 plan165.1 885836659956 1031236215256 8500 :=
  checked_empty (bank plan165 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section165_7 :
    Region panel165 plan165.1 1031236215256 1099511627775 3909 :=
  checked_empty (bank plan165 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut165 : Shut panel165 := by
  have s1 := Scalar.Cover.join section165_0 section165_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section165_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section165_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section165_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section165_5 (by decide) (by decide)
  have s6 := Scalar.Cover.join s5 section165_6 (by decide) (by decide)
  have s7 := Scalar.Cover.join s6 section165_7 (by decide) (by decide)
  exact finish paid165 s7 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
