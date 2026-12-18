module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 66
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 66 after testing 42,504 disjoint five-sets. -/
@[expose] def data66 : List ℕ := eval% ((delta% offer) 2438 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row66 : checked 66 data66 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
