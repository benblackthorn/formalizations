module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2144 through 2175

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2144 : Solved 2144 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
