module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 157
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 157 after testing 42,504 disjoint five-sets. -/
@[expose] def data157 : List ℕ := eval% ((delta% offer) 180496 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row157 : checked 157 data157 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
