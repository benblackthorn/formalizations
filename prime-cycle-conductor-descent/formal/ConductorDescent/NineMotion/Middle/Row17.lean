module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 17
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 17 after testing 53,130 disjoint five-sets. -/
@[expose] def data17 : List ℕ := eval% ((delta% offer) 4424 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row17 : checked 17 data17 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
