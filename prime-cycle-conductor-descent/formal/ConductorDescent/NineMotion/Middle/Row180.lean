module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 180
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 180 after testing 42,504 disjoint five-sets. -/
@[expose] def data180 : List ℕ := eval% ((delta% offer) 337921 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row180 : checked 180 data180 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
