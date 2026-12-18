module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 111
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 111 after testing 42,504 disjoint five-sets. -/
@[expose] def data111 : List ℕ := eval% ((delta% offer) 54400 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row111 : checked 111 data111 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
