module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 70
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 70 after testing 42,504 disjoint five-sets. -/
@[expose] def data70 : List ℕ := eval% ((delta% offer) 2630 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row70 : checked 70 data70 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
