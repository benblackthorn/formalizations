module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 123
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 123 after testing 42,504 disjoint five-sets. -/
@[expose] def data123 : List ℕ := eval% ((delta% offer) 90496 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row123 : checked 123 data123 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
