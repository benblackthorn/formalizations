module

public import ConductorDescent.Applications.QuarterPart179Block19

/-!
# Quarter comparison 180, intervals 38 through 39

The ordered test here covers 15209 records and marks 62.
No further comparison at eight columns is needed.
Joining the intervals accounts for all 279960 admissible records.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem section179_37 :
    Region panel179 plan179.1 1040249048392 1073718313048 8494 :=
  checked_empty (bank plan179 37) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem section179_38 :
    Region panel179 plan179.1 1073718313048 1099511627775 6715 :=
  checked_empty (bank plan179 38) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shut179 : Shut panel179 := by
  have s1 := Scalar.Cover.join section179_0 section179_1 (by decide) (by decide)
  have s2 := Scalar.Cover.join s1 section179_2 (by decide) (by decide)
  have s3 := Scalar.Cover.join s2 section179_3 (by decide) (by decide)
  have s4 := Scalar.Cover.join s3 section179_4 (by decide) (by decide)
  have s5 := Scalar.Cover.join s4 section179_5 (by decide) (by decide)
  have s6 := Scalar.Cover.join s5 section179_6 (by decide) (by decide)
  have s7 := Scalar.Cover.join s6 section179_7 (by decide) (by decide)
  have s8 := Scalar.Cover.join s7 section179_8 (by decide) (by decide)
  have s9 := Scalar.Cover.join s8 section179_9 (by decide) (by decide)
  have s10 := Scalar.Cover.join s9 section179_10 (by decide) (by decide)
  have s11 := Scalar.Cover.join s10 section179_11 (by decide) (by decide)
  have s12 := Scalar.Cover.join s11 section179_12 (by decide) (by decide)
  have s13 := Scalar.Cover.join s12 section179_13 (by decide) (by decide)
  have s14 := Scalar.Cover.join s13 section179_14 (by decide) (by decide)
  have s15 := Scalar.Cover.join s14 section179_15 (by decide) (by decide)
  have s16 := Scalar.Cover.join s15 section179_16 (by decide) (by decide)
  have s17 := Scalar.Cover.join s16 section179_17 (by decide) (by decide)
  have s18 := Scalar.Cover.join s17 section179_18 (by decide) (by decide)
  have s19 := Scalar.Cover.join s18 section179_19 (by decide) (by decide)
  have s20 := Scalar.Cover.join s19 section179_20 (by decide) (by decide)
  have s21 := Scalar.Cover.join s20 section179_21 (by decide) (by decide)
  have s22 := Scalar.Cover.join s21 section179_22 (by decide) (by decide)
  have s23 := Scalar.Cover.join s22 section179_23 (by decide) (by decide)
  have s24 := Scalar.Cover.join s23 section179_24 (by decide) (by decide)
  have s25 := Scalar.Cover.join s24 section179_25 (by decide) (by decide)
  have s26 := Scalar.Cover.join s25 section179_26 (by decide) (by decide)
  have s27 := Scalar.Cover.join s26 section179_27 (by decide) (by decide)
  have s28 := Scalar.Cover.join s27 section179_28 (by decide) (by decide)
  have s29 := Scalar.Cover.join s28 section179_29 (by decide) (by decide)
  have s30 := Scalar.Cover.join s29 section179_30 (by decide) (by decide)
  have s31 := Scalar.Cover.join s30 section179_31 (by decide) (by decide)
  have s32 := Scalar.Cover.join s31 section179_32 (by decide) (by decide)
  have s33 := Scalar.Cover.join s32 section179_33 (by decide) (by decide)
  have s34 := Scalar.Cover.join s33 section179_34 (by decide) (by decide)
  have s35 := Scalar.Cover.join s34 section179_35 (by decide) (by decide)
  have s36 := Scalar.Cover.join s35 section179_36 (by decide) (by decide)
  have s37 := Scalar.Cover.join s36 section179_37 (by decide) (by decide)
  have s38 := Scalar.Cover.join s37 section179_38 (by decide) (by decide)
  exact finish paid179 s38 (by decide +kernel)

end ConductorDescent.Pentagon.Quarter
