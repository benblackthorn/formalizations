module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 38
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 38 after testing 42,504 disjoint five-sets. -/
@[expose] def data38 : List ℕ := eval% ((delta% offer) 866 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row38 : checked 38 data38 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
