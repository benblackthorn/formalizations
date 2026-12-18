module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 154
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 154 after testing 42,504 disjoint five-sets. -/
@[expose] def data154 : List ℕ := eval% ((delta% offer) 172224 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row154 : checked 154 data154 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
