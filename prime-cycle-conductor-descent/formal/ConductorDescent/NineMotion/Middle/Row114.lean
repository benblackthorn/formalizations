module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 114
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 114 after testing 42,504 disjoint five-sets. -/
@[expose] def data114 : List ℕ := eval% ((delta% offer) 58432 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row114 : checked 114 data114 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
