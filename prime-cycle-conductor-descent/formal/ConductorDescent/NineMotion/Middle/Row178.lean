module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 178
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 178 after testing 42,504 disjoint five-sets. -/
@[expose] def data178 : List ℕ := eval% ((delta% offer) 208897 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row178 : checked 178 data178 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
