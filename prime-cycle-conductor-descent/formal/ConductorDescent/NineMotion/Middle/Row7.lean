module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 7
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 7 after testing 53,130 disjoint five-sets. -/
@[expose] def data7 : List ℕ := eval% ((delta% offer) 2384 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row7 : checked 7 data7 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
