module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 129
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 129 after testing 42,504 disjoint five-sets. -/
@[expose] def data129 : List ℕ := eval% ((delta% offer) 106816 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row129 : checked 129 data129 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
