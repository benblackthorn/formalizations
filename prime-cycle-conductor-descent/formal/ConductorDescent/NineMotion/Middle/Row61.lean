module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 61
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 61 after testing 42,504 disjoint five-sets. -/
@[expose] def data61 : List ℕ := eval% ((delta% offer) 2258 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row61 : checked 61 data61 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
