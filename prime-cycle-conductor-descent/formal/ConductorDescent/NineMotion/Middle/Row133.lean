module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 133
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 133 after testing 42,504 disjoint five-sets. -/
@[expose] def data133 : List ℕ := eval% ((delta% offer) 115216 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row133 : checked 133 data133 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
