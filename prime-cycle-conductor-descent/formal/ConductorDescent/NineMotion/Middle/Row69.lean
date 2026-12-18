module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 69
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 69 after testing 42,504 disjoint five-sets. -/
@[expose] def data69 : List ℕ := eval% ((delta% offer) 2609 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row69 : checked 69 data69 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
