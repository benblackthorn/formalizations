module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 173
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 173 after testing 42,504 disjoint five-sets. -/
@[expose] def data173 : List ℕ := eval% ((delta% offer) 401488 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row173 : checked 173 data173 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
