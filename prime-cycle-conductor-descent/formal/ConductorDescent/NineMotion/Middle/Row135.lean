module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 135
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 135 after testing 42,504 disjoint five-sets. -/
@[expose] def data135 : List ℕ := eval% ((delta% offer) 116740 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row135 : checked 135 data135 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
