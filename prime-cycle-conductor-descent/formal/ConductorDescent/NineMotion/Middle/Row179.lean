module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 179
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 179 after testing 42,504 disjoint five-sets. -/
@[expose] def data179 : List ℕ := eval% ((delta% offer) 313345 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row179 : checked 179 data179 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
