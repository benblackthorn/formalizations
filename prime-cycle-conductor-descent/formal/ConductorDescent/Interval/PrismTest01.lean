module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0000001

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test01 : accounts (canonical 1) (survivors 1) = true := by decide +kernel

end ConductorDescent.Interval.Prism
