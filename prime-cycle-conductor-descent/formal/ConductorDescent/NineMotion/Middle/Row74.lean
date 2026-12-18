module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 74
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 74 after testing 42,504 disjoint five-sets. -/
@[expose] def data74 : List ℕ := eval% ((delta% offer) 3098 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row74 : checked 74 data74 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
