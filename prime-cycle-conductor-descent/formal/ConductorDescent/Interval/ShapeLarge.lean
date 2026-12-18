module

public import ConductorDescent.Interval.ShapeAudit

/-!
# Window and incidence checks at the primes 23, 29, 31

For each ordered residue pair and each of the five arrangements,
verify the sufficient lifting test or one of the obstructions.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

theorem checked23 (w : Layout) : all w 23 := by
  rcases w with (_ | _) | (_ | (_ | _)) <;> decide +kernel

theorem checked29 (w : Layout) : all w 29 := by
  rcases w with (_ | _) | (_ | (_ | _)) <;> decide +kernel

theorem checked31 (w : Layout) : all w 31 := by
  rcases w with (_ | _) | (_ | (_ | _)) <;> decide +kernel

end ConductorDescent.Interval.Shape
