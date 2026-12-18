module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 122
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 122 after testing 42,504 disjoint five-sets. -/
@[expose] def data122 : List ℕ := eval% ((delta% offer) 88096 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row122 : checked 122 data122 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
