module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 172
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 172 after testing 42,504 disjoint five-sets. -/
@[expose] def data172 : List ℕ := eval% ((delta% offer) 397408 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row172 : checked 172 data172 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
