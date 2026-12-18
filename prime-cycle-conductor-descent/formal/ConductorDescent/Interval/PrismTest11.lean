module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0001122

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test11 : accounts (canonical 11) (survivors 11) = true := by decide +kernel

end ConductorDescent.Interval.Prism
