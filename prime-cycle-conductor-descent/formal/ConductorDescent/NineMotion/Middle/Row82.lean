module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 82
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 82 after testing 42,504 disjoint five-sets. -/
@[expose] def data82 : List ℕ := eval% ((delta% offer) 4298 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row82 : checked 82 data82 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
