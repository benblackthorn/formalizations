module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 83
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 83 after testing 42,504 disjoint five-sets. -/
@[expose] def data83 : List ℕ := eval% ((delta% offer) 4305 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row83 : checked 83 data83 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
