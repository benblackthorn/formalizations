module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 112
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 112 after testing 42,504 disjoint five-sets. -/
@[expose] def data112 : List ℕ := eval% ((delta% offer) 55360 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row112 : checked 112 data112 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
