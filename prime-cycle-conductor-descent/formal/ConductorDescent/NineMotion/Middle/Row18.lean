module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 18
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 18 after testing 53,130 disjoint five-sets. -/
@[expose] def data18 : List ℕ := eval% ((delta% offer) 4738 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row18 : checked 18 data18 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
