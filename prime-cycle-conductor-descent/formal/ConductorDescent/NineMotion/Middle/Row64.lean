module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 64
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 64 after testing 42,504 disjoint five-sets. -/
@[expose] def data64 : List ℕ := eval% ((delta% offer) 2354 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row64 : checked 64 data64 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
