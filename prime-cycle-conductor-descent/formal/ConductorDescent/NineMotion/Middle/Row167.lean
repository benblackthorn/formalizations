module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 167
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 167 after testing 42,504 disjoint five-sets. -/
@[expose] def data167 : List ℕ := eval% ((delta% offer) 272128 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row167 : checked 167 data167 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
