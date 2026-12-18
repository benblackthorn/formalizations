module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 121
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 121 after testing 42,504 disjoint five-sets. -/
@[expose] def data121 : List ℕ := eval% ((delta% offer) 85120 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row121 : checked 121 data121 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
