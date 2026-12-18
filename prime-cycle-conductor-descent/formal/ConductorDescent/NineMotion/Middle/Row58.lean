module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 58
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 58 after testing 42,504 disjoint five-sets. -/
@[expose] def data58 : List ℕ := eval% ((delta% offer) 2168 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row58 : checked 58 data58 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
