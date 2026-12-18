module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 91
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 91 after testing 42,504 disjoint five-sets. -/
@[expose] def data91 : List ℕ := eval% ((delta% offer) 8300 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row91 : checked 91 data91 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
