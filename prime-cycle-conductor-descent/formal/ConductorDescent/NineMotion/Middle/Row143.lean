module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 143
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 143 after testing 42,504 disjoint five-sets. -/
@[expose] def data143 : List ℕ := eval% ((delta% offer) 150592 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row143 : checked 143 data143 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
