module

public import ConductorDescent.Applications.QuarterPart155Block01

/-!
# Quarter comparison 156, intervals 5 through 8

The ordered test here covers 33463 records and marks 15.
No further comparison at eight columns is needed.
Joining the intervals accounts for all 67459 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section155_4 :
    Region panel155 plan155.1 554845664008 693699711776 8500 :=
  checked_empty (bank plan155 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section155_5 :
    Region panel155 plan155.1 693699711776 832168821644 8500 :=
  checked_empty (bank plan155 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section155_6 :
    Region panel155 plan155.1 832168821644 969017463100 8498 :=
  checked_empty (bank plan155 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section155_7 :
    Region panel155 plan155.1 969017463100 1099511627775 7965 :=
  checked_empty (bank plan155 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut155 : Shut panel155 := by
  have s1 := Scalar.Cover.join section155_0 section155_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section155_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section155_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section155_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section155_5 (by decide) (by decide)
  have s6 := Scalar.Cover.join s5 section155_6 (by decide) (by decide)
  have s7 := Scalar.Cover.join s6 section155_7 (by decide) (by decide)
  exact finish paid155 s7 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
