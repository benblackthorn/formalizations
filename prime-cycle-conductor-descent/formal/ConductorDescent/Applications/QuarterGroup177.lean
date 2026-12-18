module

public import ConductorDescent.Applications.QuarterPart177Block04

/-!
# Quarter comparison 178, intervals 17 through 20

The ordered test here covers 26392 records and marks 0.
No further comparison at eight columns is needed.
Joining the intervals accounts for all 162201 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section177_16 :
    Region panel177 plan177.1 917368282464 978225764568 8486 :=
  checked_empty (bank plan177 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_17 :
    Region panel177 plan177.1 978225764568 1036758958172 8495 :=
  checked_empty (bank plan177 17) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_18 :
    Region panel177 plan177.1 1036758958172 1093833203968 8489 :=
  checked_empty (bank plan177 18) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section177_19 :
    Region panel177 plan177.1 1093833203968 1099511627775 922 :=
  checked_empty (bank plan177 19) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut177 : Shut panel177 := by
  have s1 := Scalar.Cover.join section177_0 section177_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section177_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section177_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section177_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section177_5 (by decide) (by decide)
  have s6 := Scalar.Cover.join s5 section177_6 (by decide) (by decide)
  have s7 := Scalar.Cover.join s6 section177_7 (by decide) (by decide)
  have s8 := Scalar.Cover.join s7 section177_8 (by decide) (by decide)
  have s9 := Scalar.Cover.join s8 section177_9 (by decide) (by decide)
  have s10 := Scalar.Cover.join s9 section177_10 (by decide) (by decide)
  have s11 := Scalar.Cover.join s10 section177_11 (by decide) (by decide)
  have s12 := Scalar.Cover.join s11 section177_12 (by decide) (by decide)
  have s13 := Scalar.Cover.join s12 section177_13 (by decide) (by decide)
  have s14 := Scalar.Cover.join s13 section177_14 (by decide) (by decide)
  have s15 := Scalar.Cover.join s14 section177_15 (by decide) (by decide)
  have s16 := Scalar.Cover.join s15 section177_16 (by decide) (by decide)
  have s17 := Scalar.Cover.join s16 section177_17 (by decide) (by decide)
  have s18 := Scalar.Cover.join s17 section177_18 (by decide) (by decide)
  have s19 := Scalar.Cover.join s18 section177_19 (by decide) (by decide)
  exact finish paid177 s19 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
