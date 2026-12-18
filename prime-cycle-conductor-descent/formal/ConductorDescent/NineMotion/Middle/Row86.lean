module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 86
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 86 after testing 42,504 disjoint five-sets. -/
@[expose] def data86 : List ℕ := eval% ((delta% offer) 4425 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row86 : checked 86 data86 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
