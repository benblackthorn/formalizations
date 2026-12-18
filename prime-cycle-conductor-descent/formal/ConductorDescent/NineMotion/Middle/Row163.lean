module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 163
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 163 after testing 42,504 disjoint five-sets. -/
@[expose] def data163 : List ℕ := eval% ((delta% offer) 205072 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row163 : checked 163 data163 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
