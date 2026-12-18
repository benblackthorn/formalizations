module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 20
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 20 after testing 53,130 disjoint five-sets. -/
@[expose] def data20 : List ℕ := eval% ((delta% offer) 5156 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row20 : checked 20 data20 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
