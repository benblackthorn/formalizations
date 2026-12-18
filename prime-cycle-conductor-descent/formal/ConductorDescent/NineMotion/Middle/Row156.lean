module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 156
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 156 after testing 42,504 disjoint five-sets. -/
@[expose] def data156 : List ℕ := eval% ((delta% offer) 176130 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row156 : checked 156 data156 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
