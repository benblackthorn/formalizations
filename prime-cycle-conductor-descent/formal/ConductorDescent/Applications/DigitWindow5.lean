module

public import ConductorDescent.Applications.DigitOffered

/-!
# The fourteen-dimensional systems at masks 325 and 326

Check all normalized tails on eight coordinates. The
remaining six unknowns use the affine tests.
-/

public section

namespace ConductorDescent.DigitCheck

theorem tails_325_0 : Excluded 2 6 8 (offered 4 2 14) 0 25000 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_325_25000 : Excluded 2 6 8 (offered 4 2 14) 25000 25000 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_325_50000 : Excluded 2 6 8 (offered 4 2 14) 50000 25000 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_325_75000 : Excluded 2 6 8 (offered 4 2 14) 75000 22656 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_326_0 : Excluded 2 6 8 (offered 5 2 14) 0 25000 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_326_25000 : Excluded 2 6 8 (offered 5 2 14) 25000 25000 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_326_50000 : Excluded 2 6 8 (offered 5 2 14) 50000 25000 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

theorem tails_326_75000 : Excluded 2 6 8 (offered 5 2 14) 75000 22656 :=
  excluded (m := 10) (t := 2) (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
