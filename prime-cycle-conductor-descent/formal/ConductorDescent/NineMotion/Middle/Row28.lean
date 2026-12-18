module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 28
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 28 after testing 53,130 disjoint five-sets. -/
@[expose] def data28 : List ℕ := eval% ((delta% offer) 208896 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row28 : checked 28 data28 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
