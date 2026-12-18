module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 33
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 33 after testing 42,504 disjoint five-sets. -/
@[expose] def data33 : List ℕ := eval% ((delta% offer) 488 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row33 : checked 33 data33 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
