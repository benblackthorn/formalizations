module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 76
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 76 after testing 42,504 disjoint five-sets. -/
@[expose] def data76 : List ℕ := eval% ((delta% offer) 3113 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row76 : checked 76 data76 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
