module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 31
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 31 after testing 53,130 disjoint five-sets. -/
@[expose] def data31 : List ℕ := eval% ((delta% offer) 399360 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row31 : checked 31 data31 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
