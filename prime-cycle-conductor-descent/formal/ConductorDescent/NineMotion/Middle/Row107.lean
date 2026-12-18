module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 107
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 107 after testing 42,504 disjoint five-sets. -/
@[expose] def data107 : List ℕ := eval% ((delta% offer) 46336 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row107 : checked 107 data107 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
