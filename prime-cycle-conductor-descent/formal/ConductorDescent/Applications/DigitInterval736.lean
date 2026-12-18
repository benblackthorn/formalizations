module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 736 through 767

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_736 : Solved 736 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
