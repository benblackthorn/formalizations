module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 169
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 169 after testing 42,504 disjoint five-sets. -/
@[expose] def data169 : List ℕ := eval% ((delta% offer) 288772 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row169 : checked 169 data169 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
