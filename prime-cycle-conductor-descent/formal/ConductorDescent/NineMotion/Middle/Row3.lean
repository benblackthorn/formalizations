module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 3
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 3 after testing 53,130 disjoint five-sets. -/
@[expose] def data3 : List ℕ := eval% ((delta% offer) 1616 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row3 : checked 3 data3 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
