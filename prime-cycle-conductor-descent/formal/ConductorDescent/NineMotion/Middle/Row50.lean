module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 50
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 50 after testing 42,504 disjoint five-sets. -/
@[expose] def data50 : List ℕ := eval% ((delta% offer) 1425 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row50 : checked 50 data50 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
