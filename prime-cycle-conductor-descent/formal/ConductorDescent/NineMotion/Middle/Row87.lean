module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 87
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 87 after testing 42,504 disjoint five-sets. -/
@[expose] def data87 : List ℕ := eval% ((delta% offer) 4646 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row87 : checked 87 data87 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
