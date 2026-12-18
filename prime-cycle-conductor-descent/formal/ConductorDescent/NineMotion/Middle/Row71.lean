module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 71
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 71 after testing 42,504 disjoint five-sets. -/
@[expose] def data71 : List ℕ := eval% ((delta% offer) 2633 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row71 : checked 71 data71 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
