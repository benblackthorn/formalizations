module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 608 through 639

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_608 : Solved 608 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
