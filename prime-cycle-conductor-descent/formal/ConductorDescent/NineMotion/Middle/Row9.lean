module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 9
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 9 after testing 53,130 disjoint five-sets. -/
@[expose] def data9 : List ℕ := eval% ((delta% offer) 2632 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row9 : checked 9 data9 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
