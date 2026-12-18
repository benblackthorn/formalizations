module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 57
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 57 after testing 42,504 disjoint five-sets. -/
@[expose] def data57 : List ℕ := eval% ((delta% offer) 1797 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row57 : checked 57 data57 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
