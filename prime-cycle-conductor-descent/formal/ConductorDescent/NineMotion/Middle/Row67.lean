module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 67
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 67 after testing 42,504 disjoint five-sets. -/
@[expose] def data67 : List ℕ := eval% ((delta% offer) 2588 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row67 : checked 67 data67 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
