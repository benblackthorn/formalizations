module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 171
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 171 after testing 42,504 disjoint five-sets. -/
@[expose] def data171 : List ℕ := eval% ((delta% offer) 303376 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row171 : checked 171 data171 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
