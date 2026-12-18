module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 25
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 25 after testing 53,130 disjoint five-sets. -/
@[expose] def data25 : List ℕ := eval% ((delta% offer) 8740 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row25 : checked 25 data25 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
