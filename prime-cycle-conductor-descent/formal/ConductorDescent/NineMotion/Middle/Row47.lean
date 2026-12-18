module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 47
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 47 after testing 42,504 disjoint five-sets. -/
@[expose] def data47 : List ℕ := eval% ((delta% offer) 1362 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row47 : checked 47 data47 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
