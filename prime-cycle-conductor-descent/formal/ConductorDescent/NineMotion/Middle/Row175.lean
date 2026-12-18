module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 175
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 175 after testing 42,504 disjoint five-sets. -/
@[expose] def data175 : List ℕ := eval% ((delta% offer) 561312 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row175 : checked 175 data175 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
