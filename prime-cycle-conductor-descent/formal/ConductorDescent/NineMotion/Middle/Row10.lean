module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 10
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 10 after testing 53,130 disjoint five-sets. -/
@[expose] def data10 : List ℕ := eval% ((delta% offer) 2692 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row10 : checked 10 data10 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
