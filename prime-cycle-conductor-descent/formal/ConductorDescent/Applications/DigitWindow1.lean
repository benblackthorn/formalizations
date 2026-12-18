module

public import ConductorDescent.Applications.DigitOffered

/-!
# The first 270000 normalized tails at mask 175

For both exceptional codes use six unknowns and nine
parameters. Allow one additional free coordinate in the
affine solve.
-/

public section

namespace ConductorDescent.DigitCheck

theorem tails_175_0 : Excluded 2 6 9 (offered 0 2 15) 0 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_30000 : Excluded 2 6 9 (offered 0 2 15) 30000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_60000 : Excluded 2 6 9 (offered 0 2 15) 60000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_90000 : Excluded 2 6 9 (offered 0 2 15) 90000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_120000 : Excluded 2 6 9 (offered 0 2 15) 120000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_150000 : Excluded 2 6 9 (offered 0 2 15) 150000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_180000 : Excluded 2 6 9 (offered 0 2 15) 180000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_210000 : Excluded 2 6 9 (offered 0 2 15) 210000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_240000 : Excluded 2 6 9 (offered 0 2 15) 240000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
