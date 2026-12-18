module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 54
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 54 after testing 42,504 disjoint five-sets. -/
@[expose] def data54 : List ℕ := eval% ((delta% offer) 1617 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row54 : checked 54 data54 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
