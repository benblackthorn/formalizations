module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 16
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 16 after testing 53,130 disjoint five-sets. -/
@[expose] def data16 : List ℕ := eval% ((delta% offer) 4304 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row16 : checked 16 data16 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
