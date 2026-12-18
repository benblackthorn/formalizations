module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 35
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 35 after testing 42,504 disjoint five-sets. -/
@[expose] def data35 : List ℕ := eval% ((delta% offer) 740 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row35 : checked 35 data35 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
