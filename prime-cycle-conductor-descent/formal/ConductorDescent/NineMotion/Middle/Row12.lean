module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 12
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 12 after testing 53,130 disjoint five-sets. -/
@[expose] def data12 : List ℕ := eval% ((delta% offer) 3112 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row12 : checked 12 data12 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
