module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 30
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 30 after testing 53,130 disjoint five-sets. -/
@[expose] def data30 : List ℕ := eval% ((delta% offer) 337920 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row30 : checked 30 data30 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
