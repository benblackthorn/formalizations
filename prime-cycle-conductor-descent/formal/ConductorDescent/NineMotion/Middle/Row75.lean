module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 75
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 75 after testing 42,504 disjoint five-sets. -/
@[expose] def data75 : List ℕ := eval% ((delta% offer) 3110 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row75 : checked 75 data75 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
