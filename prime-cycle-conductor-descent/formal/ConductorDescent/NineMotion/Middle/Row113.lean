module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 113
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 113 after testing 42,504 disjoint five-sets. -/
@[expose] def data113 : List ℕ := eval% ((delta% offer) 57984 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row113 : checked 113 data113 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
