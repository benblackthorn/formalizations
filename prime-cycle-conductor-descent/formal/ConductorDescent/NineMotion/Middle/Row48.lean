module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 48
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 48 after testing 42,504 disjoint five-sets. -/
@[expose] def data48 : List ℕ := eval% ((delta% offer) 1377 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row48 : checked 48 data48 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
