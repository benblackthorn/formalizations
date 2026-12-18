module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 62
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 62 after testing 42,504 disjoint five-sets. -/
@[expose] def data62 : List ℕ := eval% ((delta% offer) 2273 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row62 : checked 62 data62 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
