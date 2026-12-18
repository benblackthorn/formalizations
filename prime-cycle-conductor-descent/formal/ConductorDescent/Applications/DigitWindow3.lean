module

public import ConductorDescent.Applications.DigitOffered

/-!
# The two outer and two inner codes at mask 324

The first two codes use six unknowns, the other two use
four. Each group has eight parameters.
-/

public section

namespace ConductorDescent.DigitCheck

theorem tails_324_outer_0 : Excluded 2 6 8 (offered 1 2 14) 0 2500 :=
  excluded (m := 10) (t := 3) (by decide) (by decide +kernel)

theorem tails_324_outer_2500 : Excluded 2 6 8 (offered 1 2 14) 2500 32000 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_outer_34500 : Excluded 2 6 8 (offered 1 2 14) 34500 32000 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_outer_66500 : Excluded 2 6 8 (offered 1 2 14) 66500 31156 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_inner_0 : Excluded 2 4 8 (offered 3 2 12) 0 32768 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_inner_32768 : Excluded 2 4 8 (offered 3 2 12) 32768 32768 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_inner_65536 : Excluded 2 4 8 (offered 3 2 12) 65536 32120 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
