module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 41
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 41 after testing 42,504 disjoint five-sets. -/
@[expose] def data41 : List ℕ := eval% ((delta% offer) 929 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row41 : checked 41 data41 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
