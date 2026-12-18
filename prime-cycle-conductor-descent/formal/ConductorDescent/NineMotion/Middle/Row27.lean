module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 27
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 27 after testing 53,130 disjoint five-sets. -/
@[expose] def data27 : List ℕ := eval% ((delta% offer) 184320 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row27 : checked 27 data27 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
