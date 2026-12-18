module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 182
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 182 after testing 42,504 disjoint five-sets. -/
@[expose] def data182 : List ℕ := eval% ((delta% offer) 1313281 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row182 : checked 182 data182 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
