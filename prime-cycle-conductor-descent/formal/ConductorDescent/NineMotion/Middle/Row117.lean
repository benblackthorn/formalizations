module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 117
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 117 after testing 42,504 disjoint five-sets. -/
@[expose] def data117 : List ℕ := eval% ((delta% offer) 73216 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row117 : checked 117 data117 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
