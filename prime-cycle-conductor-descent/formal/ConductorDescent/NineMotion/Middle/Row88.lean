module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 88
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 88 after testing 42,504 disjoint five-sets. -/
@[expose] def data88 : List ℕ := eval% ((delta% offer) 4739 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row88 : checked 88 data88 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
