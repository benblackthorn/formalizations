module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 134
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 134 after testing 42,504 disjoint five-sets. -/
@[expose] def data134 : List ℕ := eval% ((delta% offer) 115720 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row134 : checked 134 data134 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
