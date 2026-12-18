module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 80
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 80 after testing 42,504 disjoint five-sets. -/
@[expose] def data80 : List ℕ := eval% ((delta% offer) 4268 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row80 : checked 80 data80 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
