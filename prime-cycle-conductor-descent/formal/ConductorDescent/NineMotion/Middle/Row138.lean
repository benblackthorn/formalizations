module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 138
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 138 after testing 42,504 disjoint five-sets. -/
@[expose] def data138 : List ℕ := eval% ((delta% offer) 142080 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row138 : checked 138 data138 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
