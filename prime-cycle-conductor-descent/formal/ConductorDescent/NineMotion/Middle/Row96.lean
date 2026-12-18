module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 96
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 96 after testing 42,504 disjoint five-sets. -/
@[expose] def data96 : List ℕ := eval% ((delta% offer) 8474 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row96 : checked 96 data96 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
