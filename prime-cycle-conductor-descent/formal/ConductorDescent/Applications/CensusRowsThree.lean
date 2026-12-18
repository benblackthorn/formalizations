module

public import ConductorDescent.Applications.CensusTable

/-!
# Literal checks on pairs 19 through 27

The row and lag counts, the half-turn and both statistics are
evaluated by the kernel in groups of at most three pairs.
-/

public section

namespace ConductorDescent.Census

theorem check_6 : ∀ i : Fin 34, i.val / 3 = 6 → Checked i := by
  decide +kernel

theorem check_7 : ∀ i : Fin 34, i.val / 3 = 7 → Checked i := by
  decide +kernel

theorem check_8 : ∀ i : Fin 34, i.val / 3 = 8 → Checked i := by
  decide +kernel

end ConductorDescent.Census
