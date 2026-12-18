module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 162
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 162 after testing 42,504 disjoint five-sets. -/
@[expose] def data162 : List ℕ := eval% ((delta% offer) 201736 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row162 : checked 162 data162 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
