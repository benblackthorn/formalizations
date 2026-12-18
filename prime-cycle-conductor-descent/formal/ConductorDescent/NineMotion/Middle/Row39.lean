module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 39
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 39 after testing 42,504 disjoint five-sets. -/
@[expose] def data39 : List ℕ := eval% ((delta% offer) 908 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row39 : checked 39 data39 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
