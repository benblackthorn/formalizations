module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 29
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 29 after testing 53,130 disjoint five-sets. -/
@[expose] def data29 : List ℕ := eval% ((delta% offer) 313344 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row29 : checked 29 data29 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
