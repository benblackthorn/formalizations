module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 40
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 40 after testing 42,504 disjoint five-sets. -/
@[expose] def data40 : List ℕ := eval% ((delta% offer) 914 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row40 : checked 40 data40 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
