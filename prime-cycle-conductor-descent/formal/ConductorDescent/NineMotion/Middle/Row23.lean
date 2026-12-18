module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 23
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 23 after testing 53,130 disjoint five-sets. -/
@[expose] def data23 : List ℕ := eval% ((delta% offer) 6209 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row23 : checked 23 data23 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
