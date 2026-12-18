module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0010122

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test15 : accounts (canonical 15) (survivors 15) = true := by decide +kernel

end ConductorDescent.Interval.Prism
