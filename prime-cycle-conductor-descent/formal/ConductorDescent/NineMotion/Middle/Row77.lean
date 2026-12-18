module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 77
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 77 after testing 42,504 disjoint five-sets. -/
@[expose] def data77 : List ℕ := eval% ((delta% offer) 3141 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row77 : checked 77 data77 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
