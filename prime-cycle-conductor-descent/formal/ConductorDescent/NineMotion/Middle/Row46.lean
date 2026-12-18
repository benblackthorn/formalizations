module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 46
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 46 after testing 42,504 disjoint five-sets. -/
@[expose] def data46 : List ℕ := eval% ((delta% offer) 1356 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row46 : checked 46 data46 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
