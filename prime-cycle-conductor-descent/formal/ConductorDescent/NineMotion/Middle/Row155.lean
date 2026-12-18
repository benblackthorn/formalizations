module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 155
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 155 after testing 42,504 disjoint five-sets. -/
@[expose] def data155 : List ℕ := eval% ((delta% offer) 172560 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row155 : checked 155 data155 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
