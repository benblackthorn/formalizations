module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 127
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 127 after testing 42,504 disjoint five-sets. -/
@[expose] def data127 : List ℕ := eval% ((delta% offer) 94216 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row127 : checked 127 data127 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
