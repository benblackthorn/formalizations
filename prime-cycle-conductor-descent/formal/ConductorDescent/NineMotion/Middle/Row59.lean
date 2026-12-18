module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 59
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 59 after testing 42,504 disjoint five-sets. -/
@[expose] def data59 : List ℕ := eval% ((delta% offer) 2228 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row59 : checked 59 data59 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
