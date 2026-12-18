module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 165
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 165 after testing 42,504 disjoint five-sets. -/
@[expose] def data165 : List ℕ := eval% ((delta% offer) 214018 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row165 : checked 165 data165 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
