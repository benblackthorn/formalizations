module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 32
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 32 after testing 53,130 disjoint five-sets. -/
@[expose] def data32 : List ℕ := eval% ((delta% offer) 1313280 53130
  (delta% four) ((delta% Pairs.suggest) (delta% Catalogue.entries) 4))

theorem row32 : checked 32 data32 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
