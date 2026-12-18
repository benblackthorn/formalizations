module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 149
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 149 after testing 42,504 disjoint five-sets. -/
@[expose] def data149 : List ℕ := eval% ((delta% offer) 166272 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row149 : checked 149 data149 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
