module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 21
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 21 after testing 53,130 disjoint five-sets. -/
@[expose] def data21 : List ℕ := eval% ((delta% offer) 5186 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row21 : checked 21 data21 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
