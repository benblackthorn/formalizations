module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 118
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 118 after testing 42,504 disjoint five-sets. -/
@[expose] def data118 : List ℕ := eval% ((delta% offer) 77056 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row118 : checked 118 data118 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
