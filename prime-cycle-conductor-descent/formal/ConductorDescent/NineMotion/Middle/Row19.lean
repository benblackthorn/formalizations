module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 19
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 19 after testing 53,130 disjoint five-sets. -/
@[expose] def data19 : List ℕ := eval% ((delta% offer) 4865 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row19 : checked 19 data19 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
