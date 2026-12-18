module

public import ConductorDescent.Applications.QuarterPart103Block01

/-!
# Quarter comparison 104, intervals 4 through 6

The ordered test here covers 19045 records and marks 92.
No further comparison at eight columns is needed.
Joining the intervals accounts for all 44540 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section103_3 :
    Region panel103 plan103.1 637300911956 839034774908 8499 :=
  checked_empty (bank plan103 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section103_4 :
    Region panel103 plan103.1 839034774908 1049710595096 8496 :=
  checked_empty (bank plan103 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section103_5 :
    Region panel103 plan103.1 1049710595096 1099511627775 2050 :=
  checked_empty (bank plan103 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut103 : Shut panel103 := by
  have s1 := Scalar.Cover.join section103_0 section103_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section103_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section103_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section103_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section103_5 (by decide) (by decide)
  exact finish paid103 s5 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
