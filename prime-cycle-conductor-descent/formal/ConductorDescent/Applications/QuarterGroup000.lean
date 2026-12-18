module

public import ConductorDescent.Applications.QuarterPart000Block04

/-!
# Quarter comparison 1, intervals 16 through 18

The ordered test here covers 1005 records and marks 238.
The disjointness tests for eight columns exclude the 176 requests.
Joining the intervals accounts for all 6612 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section0_15 :
    Region panel0 plan0.1 926891775652 1014741534316 490 :=
  checked_empty (bank plan0 15) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem settled0_16 : Settled panel0 (bank plan0 16).2.2.2 :=
  Eighth.settle (by decide +kernel)

theorem section0_16 :
    Region panel0 plan0.1 1014741534316 1094028842044 457 :=
  checked (bank plan0 16) (by decide +kernel) (by decide +kernel) settled0_16

theorem section0_17 :
    Region panel0 plan0.1 1094028842044 1099511627775 58 :=
  checked_empty (bank plan0 17) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut0 : Shut panel0 := by
  have s1 := Scalar.Cover.join section0_0 section0_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section0_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section0_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section0_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section0_5 (by decide) (by decide)
  have s6 := Scalar.Cover.join s5 section0_6 (by decide) (by decide)
  have s7 := Scalar.Cover.join s6 section0_7 (by decide) (by decide)
  have s8 := Scalar.Cover.join s7 section0_8 (by decide) (by decide)
  have s9 := Scalar.Cover.join s8 section0_9 (by decide) (by decide)
  have s10 := Scalar.Cover.join s9 section0_10 (by decide) (by decide)
  have s11 := Scalar.Cover.join s10 section0_11 (by decide) (by decide)
  have s12 := Scalar.Cover.join s11 section0_12 (by decide) (by decide)
  have s13 := Scalar.Cover.join s12 section0_13 (by decide) (by decide)
  have s14 := Scalar.Cover.join s13 section0_14 (by decide) (by decide)
  have s15 := Scalar.Cover.join s14 section0_15 (by decide) (by decide)
  have s16 := Scalar.Cover.join s15 section0_16 (by decide) (by decide)
  have s17 := Scalar.Cover.join s16 section0_17 (by decide) (by decide)
  exact finish paid0 s17 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
