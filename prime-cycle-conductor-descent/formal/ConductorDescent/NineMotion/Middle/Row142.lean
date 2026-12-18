module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 142
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 142 after testing 42,504 disjoint five-sets. -/
@[expose] def data142 : List ℕ := eval% ((delta% offer) 150144 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row142 : checked 142 data142 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
