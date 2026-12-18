module

public import ConductorDescent.NineMotion.Middle.Charges

/-!
# All weighted tests when the first mask has size 5
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

/-- Weighted targets for a first mask of size five, verified against all catalogue entries. -/
@[expose] def targets5 : List ℕ :=
  eval% ((delta% suggest) (delta% Catalogue.entries) 5)

theorem verified5 : required 5 113 = targets5 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Pairs
