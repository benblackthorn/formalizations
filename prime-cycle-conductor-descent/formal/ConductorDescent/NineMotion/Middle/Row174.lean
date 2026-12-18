module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 174
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 174 after testing 42,504 disjoint five-sets. -/
@[expose] def data174 : List ℕ := eval% ((delta% offer) 543264 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row174 : checked 174 data174 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
