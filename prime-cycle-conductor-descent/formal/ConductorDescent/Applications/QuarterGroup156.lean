module

public import ConductorDescent.Applications.QuarterPart156Block01

/-!
# Quarter comparison 157, intervals 5 through 8

The ordered test here covers 33858 records and marks 17.
No further comparison at eight columns is needed.
Joining the intervals accounts for all 67856 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section156_4 :
    Region panel156 plan156.1 552440065536 689507789516 8500 :=
  checked_empty (bank plan156 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section156_5 :
    Region panel156 plan156.1 689507789516 826803902568 8500 :=
  checked_empty (bank plan156 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section156_6 :
    Region panel156 plan156.1 826803902568 964403635168 8498 :=
  checked_empty (bank plan156 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section156_7 :
    Region panel156 plan156.1 964403635168 1099511627775 8360 :=
  checked_empty (bank plan156 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut156 : Shut panel156 := by
  have s1 := Scalar.Cover.join section156_0 section156_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section156_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section156_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section156_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section156_5 (by decide) (by decide)
  have s6 := Scalar.Cover.join s5 section156_6 (by decide) (by decide)
  have s7 := Scalar.Cover.join s6 section156_7 (by decide) (by decide)
  exact finish paid156 s7 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
