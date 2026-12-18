module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 128
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 128 after testing 42,504 disjoint five-sets. -/
@[expose] def data128 : List ℕ := eval% ((delta% offer) 100992 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row128 : checked 128 data128 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
