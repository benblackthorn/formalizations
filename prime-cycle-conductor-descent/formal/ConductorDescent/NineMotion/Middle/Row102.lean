module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 102
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 102 after testing 42,504 disjoint five-sets. -/
@[expose] def data102 : List ℕ := eval% ((delta% offer) 16538 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row102 : checked 102 data102 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
