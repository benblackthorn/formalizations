module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 73
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 73 after testing 42,504 disjoint five-sets. -/
@[expose] def data73 : List ℕ := eval% ((delta% offer) 2819 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row73 : checked 73 data73 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
