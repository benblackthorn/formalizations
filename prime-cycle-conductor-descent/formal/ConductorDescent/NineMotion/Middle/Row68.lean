module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 68
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 68 after testing 42,504 disjoint five-sets. -/
@[expose] def data68 : List ℕ := eval% ((delta% offer) 2602 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row68 : checked 68 data68 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
