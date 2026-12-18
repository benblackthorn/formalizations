module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 22
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 22 after testing 53,130 disjoint five-sets. -/
@[expose] def data22 : List ℕ := eval% ((delta% offer) 5249 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row22 : checked 22 data22 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
