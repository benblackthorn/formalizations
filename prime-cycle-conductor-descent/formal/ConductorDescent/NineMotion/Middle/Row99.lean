module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 99
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 99 after testing 42,504 disjoint five-sets. -/
@[expose] def data99 : List ℕ := eval% ((delta% offer) 8741 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row99 : checked 99 data99 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
