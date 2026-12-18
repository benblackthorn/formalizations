module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 170
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 170 after testing 42,504 disjoint five-sets. -/
@[expose] def data170 : List ℕ := eval% ((delta% offer) 296320 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row170 : checked 170 data170 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
