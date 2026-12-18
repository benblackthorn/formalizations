module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 101
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 101 after testing 42,504 disjoint five-sets. -/
@[expose] def data101 : List ℕ := eval% ((delta% offer) 16490 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row101 : checked 101 data101 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
