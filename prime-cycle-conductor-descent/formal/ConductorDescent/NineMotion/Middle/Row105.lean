module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 105
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 105 after testing 42,504 disjoint five-sets. -/
@[expose] def data105 : List ℕ := eval% ((delta% offer) 16910 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row105 : checked 105 data105 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
