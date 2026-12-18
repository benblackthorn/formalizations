module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 51
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 51 after testing 42,504 disjoint five-sets. -/
@[expose] def data51 : List ℕ := eval% ((delta% offer) 1580 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row51 : checked 51 data51 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
