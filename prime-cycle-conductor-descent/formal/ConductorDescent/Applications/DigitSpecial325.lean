module

public import ConductorDescent.Applications.DigitSolved

/-!
# Mixed orientations on mask 325

These four systems have thirteen free coordinates. Test their
seven remaining parameters after the six unknowns.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2601 : Solved 2601 2 :=
  solved (k := 6) (e := 7) (m := 11) (t := 2) (by decide) (by decide) (by decide +kernel)

theorem solved_2605 : Solved 2605 2 :=
  solved (k := 6) (e := 7) (m := 11) (t := 2) (by decide) (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
