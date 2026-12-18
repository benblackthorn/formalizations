module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 2
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 2 after testing 53,130 disjoint five-sets. -/
@[expose] def data2 : List ℕ := eval% ((delta% offer) 1424 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row2 : checked 2 data2 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
