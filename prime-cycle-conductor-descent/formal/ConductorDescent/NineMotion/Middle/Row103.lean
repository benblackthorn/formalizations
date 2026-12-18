module

public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Checking both masks for representative 103
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- Candidate residuals for seed 103 after testing 42,504 disjoint five-sets. -/
@[expose] def data103 : List ℕ := eval% ((delta% offer) 16550 42504
  (delta% five) ((delta% Pairs.suggest) (delta% Catalogue.entries) 5))

theorem row103 : checked 103 data103 := by
  unfold checked sorted
  decide +kernel

end ConductorDescent.NineMotion.Middle.Rows
