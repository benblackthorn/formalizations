module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 84
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 84 after testing 42,504 disjoint five-sets. -/
@[expose] def data84 : List ℕ := eval% ((delta% offer) 4380 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row84 : checked 84 data84 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
