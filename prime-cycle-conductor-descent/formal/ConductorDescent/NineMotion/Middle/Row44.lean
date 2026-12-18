module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 44
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 44 after testing 42,504 disjoint five-sets. -/
@[expose] def data44 : List ℕ := eval% ((delta% offer) 1250 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row44 : checked 44 data44 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
