module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 53
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 53 after testing 42,504 disjoint five-sets. -/
@[expose] def data53 : List ℕ := eval% ((delta% offer) 1610 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row53 : checked 53 data53 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
