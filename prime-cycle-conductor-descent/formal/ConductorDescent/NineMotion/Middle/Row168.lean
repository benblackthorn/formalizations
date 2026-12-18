module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 168
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 168 after testing 42,504 disjoint five-sets. -/
@[expose] def data168 : List ℕ := eval% ((delta% offer) 273024 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row168 : checked 168 data168 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
