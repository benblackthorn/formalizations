module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 11
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 11 after testing 53,130 disjoint five-sets. -/
@[expose] def data11 : List ℕ := eval% ((delta% offer) 2818 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row11 : checked 11 data11 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
