module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 120
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 120 after testing 42,504 disjoint five-sets. -/
@[expose] def data120 : List ℕ := eval% ((delta% offer) 79936 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row120 : checked 120 data120 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
