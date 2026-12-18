module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 176
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 176 after testing 42,504 disjoint five-sets. -/
@[expose] def data176 : List ℕ := eval% ((delta% offer) 122881 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row176 : checked 176 data176 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
