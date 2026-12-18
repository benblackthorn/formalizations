module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 109
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 109 after testing 42,504 disjoint five-sets. -/
@[expose] def data109 : List ℕ := eval% ((delta% offer) 52480 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row109 : checked 109 data109 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
