module

public import ConductorDescent.Applications.DigitOffered

/-!
# The mixed orientations at mask 324

Use the seven additional coordinates as tail parameters.
For solutions supported entirely on the first twelve
coordinates split again after the first four.
-/

public section

namespace ConductorDescent.DigitCheck

theorem tails_324_mixed_0 : Excluded 4 12 7 (offered 2 4 19) 0 4000 :=
  excluded (m := 16) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_mixed_4000 : Excluded 4 12 7 (offered 2 4 19) 4000 4000 :=
  excluded (m := 16) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_mixed_8000 : Excluded 4 12 7 (offered 2 4 19) 8000 4000 :=
  excluded (m := 16) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_mixed_12000 : Excluded 4 12 7 (offered 2 4 19) 12000 4000 :=
  excluded (m := 16) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_mixed_16000 : Excluded 4 12 7 (offered 2 4 19) 16000 3531 :=
  excluded (m := 16) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_lower_0 : Excluded 4 4 8 (offered 2 4 19) 0 16384 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_lower_16384 : Excluded 4 4 8 (offered 2 4 19) 16384 16384 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_lower_32768 : Excluded 4 4 8 (offered 2 4 19) 32768 16384 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_lower_49152 : Excluded 4 4 8 (offered 2 4 19) 49152 16384 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_lower_65536 : Excluded 4 4 8 (offered 2 4 19) 65536 16384 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

theorem tails_324_lower_81920 : Excluded 4 4 8 (offered 2 4 19) 81920 15736 :=
  excluded (m := 6) (t := 2) (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
