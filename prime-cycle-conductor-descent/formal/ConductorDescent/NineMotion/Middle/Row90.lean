module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 90
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 90 after testing 42,504 disjoint five-sets. -/
@[expose] def data90 : List ℕ := eval% ((delta% offer) 5187 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row90 : checked 90 data90 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
