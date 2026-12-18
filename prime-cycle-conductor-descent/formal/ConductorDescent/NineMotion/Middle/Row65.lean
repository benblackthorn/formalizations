module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 65
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 65 after testing 42,504 disjoint five-sets. -/
@[expose] def data65 : List ℕ := eval% ((delta% offer) 2385 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row65 : checked 65 data65 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
