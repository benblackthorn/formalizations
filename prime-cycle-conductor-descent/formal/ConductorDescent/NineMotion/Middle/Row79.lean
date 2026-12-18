module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 79
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 79 after testing 42,504 disjoint five-sets. -/
@[expose] def data79 : List ℕ := eval% ((delta% offer) 4212 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row79 : checked 79 data79 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
