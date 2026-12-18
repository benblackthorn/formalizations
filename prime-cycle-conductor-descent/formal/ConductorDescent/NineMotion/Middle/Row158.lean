module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 158
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 158 after testing 42,504 disjoint five-sets. -/
@[expose] def data158 : List ℕ := eval% ((delta% offer) 181252 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row158 : checked 158 data158 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
