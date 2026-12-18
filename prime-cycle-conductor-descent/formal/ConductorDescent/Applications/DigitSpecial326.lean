module

public import ConductorDescent.Applications.DigitSolved

/-!
# Mixed orientations on mask 326

These four systems have thirteen free coordinates. Test their
seven remaining parameters after the six unknowns.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2609 : Solved 2609 2 :=
  solved (k := 6) (e := 7) (m := 11) (t := 2) (by decide) (by decide) (by decide +kernel)

theorem solved_2613 : Solved 2613 2 :=
  solved (k := 6) (e := 7) (m := 11) (t := 2) (by decide) (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
