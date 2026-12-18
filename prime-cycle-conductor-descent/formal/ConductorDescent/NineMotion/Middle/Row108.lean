module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 108
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 108 after testing 42,504 disjoint five-sets. -/
@[expose] def data108 : List ℕ := eval% ((delta% offer) 47232 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row108 : checked 108 data108 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
