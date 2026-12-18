module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 13
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 13 after testing 53,130 disjoint five-sets. -/
@[expose] def data13 : List ℕ := eval% ((delta% offer) 3140 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row13 : checked 13 data13 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
