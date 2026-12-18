module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 136
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 136 after testing 42,504 disjoint five-sets. -/
@[expose] def data136 : List ℕ := eval% ((delta% offer) 118786 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row136 : checked 136 data136 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
