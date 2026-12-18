module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 150
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 150 after testing 42,504 disjoint five-sets. -/
@[expose] def data150 : List ℕ := eval% ((delta% offer) 166464 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row150 : checked 150 data150 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
