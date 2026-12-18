module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 151
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 151 after testing 42,504 disjoint five-sets. -/
@[expose] def data151 : List ℕ := eval% ((delta% offer) 168256 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row151 : checked 151 data151 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
