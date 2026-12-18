module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 81
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 81 after testing 42,504 disjoint five-sets. -/
@[expose] def data81 : List ℕ := eval% ((delta% offer) 4274 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row81 : checked 81 data81 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
