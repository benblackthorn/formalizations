module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 177
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 177 after testing 42,504 disjoint five-sets. -/
@[expose] def data177 : List ℕ := eval% ((delta% offer) 184321 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row177 : checked 177 data177 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
