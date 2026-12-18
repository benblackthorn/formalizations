module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 141
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 141 after testing 42,504 disjoint five-sets. -/
@[expose] def data141 : List ℕ := eval% ((delta% offer) 149248 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row141 : checked 141 data141 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
