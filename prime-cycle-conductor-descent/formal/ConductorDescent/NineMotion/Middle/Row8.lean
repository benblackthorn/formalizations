module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 8
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 8 after testing 53,130 disjoint five-sets. -/
@[expose] def data8 : List ℕ := eval% ((delta% offer) 2608 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row8 : checked 8 data8 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
