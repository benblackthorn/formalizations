module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 181
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 181 after testing 42,504 disjoint five-sets. -/
@[expose] def data181 : List ℕ := eval% ((delta% offer) 399361 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row181 : checked 181 data181 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
