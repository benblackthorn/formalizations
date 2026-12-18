module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 137
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 137 after testing 42,504 disjoint five-sets. -/
@[expose] def data137 : List ℕ := eval% ((delta% offer) 138496 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row137 : checked 137 data137 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
