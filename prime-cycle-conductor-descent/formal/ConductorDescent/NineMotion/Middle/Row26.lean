module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 26
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 26 after testing 53,130 disjoint five-sets. -/
@[expose] def data26 : List ℕ := eval% ((delta% offer) 122880 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row26 : checked 26 data26 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
