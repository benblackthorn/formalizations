module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 147
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 147 after testing 42,504 disjoint five-sets. -/
@[expose] def data147 : List ℕ := eval% ((delta% offer) 159748 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row147 : checked 147 data147 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
