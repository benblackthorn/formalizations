module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 152
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 152 after testing 42,504 disjoint five-sets. -/
@[expose] def data152 : List ℕ := eval% ((delta% offer) 168480 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row152 : checked 152 data152 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
