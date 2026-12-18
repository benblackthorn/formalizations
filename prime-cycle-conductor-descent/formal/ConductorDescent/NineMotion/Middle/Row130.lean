module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 130
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 130 after testing 42,504 disjoint five-sets. -/
@[expose] def data130 : List ℕ := eval% ((delta% offer) 107040 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row130 : checked 130 data130 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
