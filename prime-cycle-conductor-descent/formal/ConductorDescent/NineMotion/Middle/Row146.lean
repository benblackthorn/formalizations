module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 146
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 146 after testing 42,504 disjoint five-sets. -/
@[expose] def data146 : List ℕ := eval% ((delta% offer) 157704 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row146 : checked 146 data146 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
