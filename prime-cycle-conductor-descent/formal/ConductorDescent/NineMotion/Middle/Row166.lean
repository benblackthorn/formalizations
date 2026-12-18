module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 166
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 166 after testing 42,504 disjoint five-sets. -/
@[expose] def data166 : List ℕ := eval% ((delta% offer) 269440 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row166 : checked 166 data166 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
