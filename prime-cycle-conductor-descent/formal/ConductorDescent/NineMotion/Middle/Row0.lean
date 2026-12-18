module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 0
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 0 after testing 53,130 disjoint five-sets. -/
@[expose] def data0 : List ℕ := eval% ((delta% offer) 928 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row0 : checked 0 data0 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
