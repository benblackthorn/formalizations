module

public import Mathlib.Data.Int.Basic

/-!
# Coefficients of the integer tests

The first list is the kernel obtained from two zero-sum rows.
The second gives a multiplier for each distance up to reflection.
The other row of multipliers is obtained by subtracting each
entry from 512. The search uses the same lists as the checked bounds.
-/

public section

namespace ConductorDescent.NineMotion.Middle

/-- Coefficients in lag order from zero to twenty-eight. -/
@[expose]
def kernelCoefficients : List ℤ :=
  [1012, 605, 181, -255, -676, -1069, -1405, -1682, -1879, -1990, -2002,
    -1923, -1752, -1507, -1187, -812, -394, 33, 465, 872, 1244, 1550,
    1789, 1943, 2009, 1979, 1851, 1642, 1358]

/-- One multiplier for each distance up to reflection. -/
@[expose]
def multiplierCoefficients : List ℤ :=
  [0, 506, 488, 460, 422, 376, 324, 270, 215, 161, 112, 70, 37, 13, 2]

end ConductorDescent.NineMotion.Middle
