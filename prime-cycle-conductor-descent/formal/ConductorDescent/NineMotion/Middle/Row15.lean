module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 15
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 15 after testing 53,130 disjoint five-sets. -/
@[expose] def data15 : List ℕ := eval% ((delta% offer) 3329 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row15 : checked 15 data15 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
