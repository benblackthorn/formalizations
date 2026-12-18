module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 52
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 52 after testing 42,504 disjoint five-sets. -/
@[expose] def data52 : List ℕ := eval% ((delta% offer) 1586 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row52 : checked 52 data52 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
