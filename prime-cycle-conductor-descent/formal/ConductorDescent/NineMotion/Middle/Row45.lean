module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 45
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 45 after testing 42,504 disjoint five-sets. -/
@[expose] def data45 : List ℕ := eval% ((delta% offer) 1332 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row45 : checked 45 data45 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
