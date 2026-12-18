module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 95
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 95 after testing 42,504 disjoint five-sets. -/
@[expose] def data95 : List ℕ := eval% ((delta% offer) 8369 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row95 : checked 95 data95 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
