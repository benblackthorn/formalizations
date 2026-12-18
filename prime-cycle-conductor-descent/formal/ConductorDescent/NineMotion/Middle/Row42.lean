module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 42
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 42 after testing 42,504 disjoint five-sets. -/
@[expose] def data42 : List ℕ := eval% ((delta% offer) 1208 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row42 : checked 42 data42 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
