module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2016 through 2047

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2016 : Solved 2016 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
