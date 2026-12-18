module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 36
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 36 after testing 42,504 disjoint five-sets. -/
@[expose] def data36 : List ℕ := eval% ((delta% offer) 824 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row36 : checked 36 data36 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
