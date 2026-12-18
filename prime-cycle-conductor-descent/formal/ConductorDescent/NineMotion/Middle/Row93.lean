module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 93
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 93 after testing 42,504 disjoint five-sets. -/
@[expose] def data93 : List ℕ := eval% ((delta% offer) 8348 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row93 : checked 93 data93 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
