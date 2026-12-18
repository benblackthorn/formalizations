module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 4
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 4 after testing 53,130 disjoint five-sets. -/
@[expose] def data4 : List ℕ := eval% ((delta% offer) 1672 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row4 : checked 4 data4 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
