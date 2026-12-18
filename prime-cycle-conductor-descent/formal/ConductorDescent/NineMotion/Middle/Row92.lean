module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 92
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 92 after testing 42,504 disjoint five-sets. -/
@[expose] def data92 : List ℕ := eval% ((delta% offer) 8306 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row92 : checked 92 data92 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
