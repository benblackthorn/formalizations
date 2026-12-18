module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 56
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 56 after testing 42,504 disjoint five-sets. -/
@[expose] def data56 : List ℕ := eval% ((delta% offer) 1673 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row56 : checked 56 data56 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
