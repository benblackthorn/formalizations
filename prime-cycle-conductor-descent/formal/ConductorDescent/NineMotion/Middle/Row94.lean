module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 94
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 94 after testing 42,504 disjoint five-sets. -/
@[expose] def data94 : List ℕ := eval% ((delta% offer) 8362 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row94 : checked 94 data94 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
