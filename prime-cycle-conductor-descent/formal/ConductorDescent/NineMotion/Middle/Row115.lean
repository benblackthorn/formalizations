module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 115
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 115 after testing 42,504 disjoint five-sets. -/
@[expose] def data115 : List ℕ := eval% ((delta% offer) 59424 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row115 : checked 115 data115 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
