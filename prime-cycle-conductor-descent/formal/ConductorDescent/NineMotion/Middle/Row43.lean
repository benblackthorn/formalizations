module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 43
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 43 after testing 42,504 disjoint five-sets. -/
@[expose] def data43 : List ℕ := eval% ((delta% offer) 1236 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row43 : checked 43 data43 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
