module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 132
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 132 after testing 42,504 disjoint five-sets. -/
@[expose] def data132 : List ℕ := eval% ((delta% offer) 110596 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row132 : checked 132 data132 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
