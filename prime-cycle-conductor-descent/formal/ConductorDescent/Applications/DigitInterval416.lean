module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 416 through 447

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_416 : Solved 416 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
