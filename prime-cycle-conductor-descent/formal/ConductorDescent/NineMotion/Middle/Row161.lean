module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 161
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 161 after testing 42,504 disjoint five-sets. -/
@[expose] def data161 : List ℕ := eval% ((delta% offer) 200992 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row161 : checked 161 data161 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
