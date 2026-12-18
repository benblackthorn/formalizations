module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 55
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 55 after testing 42,504 disjoint five-sets. -/
@[expose] def data55 : List ℕ := eval% ((delta% offer) 1670 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row55 : checked 55 data55 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
