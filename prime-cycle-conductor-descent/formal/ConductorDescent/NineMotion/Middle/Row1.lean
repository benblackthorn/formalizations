module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 1
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 1 after testing 53,130 disjoint five-sets. -/
@[expose] def data1 : List ℕ := eval% ((delta% offer) 1376 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row1 : checked 1 data1 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
