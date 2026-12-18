module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 14
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 14 after testing 53,130 disjoint five-sets. -/
@[expose] def data14 : List ℕ := eval% ((delta% offer) 3202 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row14 : checked 14 data14 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
