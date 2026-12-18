module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 704 through 735

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_704 : Solved 704 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
