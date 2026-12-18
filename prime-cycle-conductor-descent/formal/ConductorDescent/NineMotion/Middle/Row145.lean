module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 145
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 145 after testing 42,504 disjoint five-sets. -/
@[expose] def data145 : List ℕ := eval% ((delta% offer) 155968 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row145 : checked 145 data145 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
