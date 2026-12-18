module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 24
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 24 after testing 53,130 disjoint five-sets. -/
@[expose] def data24 : List ℕ := eval% ((delta% offer) 8368 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row24 : checked 24 data24 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
