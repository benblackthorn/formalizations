module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 153
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 153 after testing 42,504 disjoint five-sets. -/
@[expose] def data153 : List ℕ := eval% ((delta% offer) 169992 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row153 : checked 153 data153 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
