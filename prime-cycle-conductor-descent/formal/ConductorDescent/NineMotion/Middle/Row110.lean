module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 110
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 110 after testing 42,504 disjoint five-sets. -/
@[expose] def data110 : List ℕ := eval% ((delta% offer) 54016 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row110 : checked 110 data110 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
