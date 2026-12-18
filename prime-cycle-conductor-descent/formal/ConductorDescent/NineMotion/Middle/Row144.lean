module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 144
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 144 after testing 42,504 disjoint five-sets. -/
@[expose] def data144 : List ℕ := eval% ((delta% offer) 152608 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row144 : checked 144 data144 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
