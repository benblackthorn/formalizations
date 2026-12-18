module

public import ConductorDescent.Applications.DigitOffered

/-!
# The remaining normalized tails at mask 175

Check all remaining ranges. The shorter window beginning
at 453000 allows two additional free unknowns.
-/

public section

namespace ConductorDescent.DigitCheck

theorem tails_175_270000 : Excluded 2 6 9 (offered 0 2 15) 270000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_300000 : Excluded 2 6 9 (offered 0 2 15) 300000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_330000 : Excluded 2 6 9 (offered 0 2 15) 330000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_360000 : Excluded 2 6 9 (offered 0 2 15) 360000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_390000 : Excluded 2 6 9 (offered 0 2 15) 390000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_420000 : Excluded 2 6 9 (offered 0 2 15) 420000 30000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_450000 : Excluded 2 6 9 (offered 0 2 15) 450000 3000 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

theorem tails_175_453000 : Excluded 2 6 9 (offered 0 2 15) 453000 1000 :=
  excluded (m := 11) (t := 3) (by decide) (by decide +kernel)

theorem tails_175_454000 : Excluded 2 6 9 (offered 0 2 15) 454000 34281 :=
  excluded (m := 11) (t := 2) (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
