module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 34
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 34 after testing 42,504 disjoint five-sets. -/
@[expose] def data34 : List ℕ := eval% ((delta% offer) 728 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row34 : checked 34 data34 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
