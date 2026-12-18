module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 164
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 164 after testing 42,504 disjoint five-sets. -/
@[expose] def data164 : List ℕ := eval% ((delta% offer) 206850 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row164 : checked 164 data164 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
