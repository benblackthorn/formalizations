module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 63
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 63 after testing 42,504 disjoint five-sets. -/
@[expose] def data63 : List ℕ := eval% ((delta% offer) 2348 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row63 : checked 63 data63 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
