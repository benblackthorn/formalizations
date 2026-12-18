module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 160
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 160 after testing 42,504 disjoint five-sets. -/
@[expose] def data160 : List ℕ := eval% ((delta% offer) 198016 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row160 : checked 160 data160 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
