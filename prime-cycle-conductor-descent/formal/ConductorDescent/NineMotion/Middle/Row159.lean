module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 159
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 159 after testing 42,504 disjoint five-sets. -/
@[expose] def data159 : List ℕ := eval% ((delta% offer) 182274 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row159 : checked 159 data159 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
