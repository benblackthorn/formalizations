module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 140
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 140 after testing 42,504 disjoint five-sets. -/
@[expose] def data140 : List ℕ := eval% ((delta% offer) 145440 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row140 : checked 140 data140 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
