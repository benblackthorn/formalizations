module

public import ConductorDescent.Applications.CensusTable

/-!
# Literal checks on pairs 1 through 9

The row and lag counts, the half-turn and both statistics are
evaluated by the kernel in groups of at most three pairs.
-/

public section

namespace ConductorDescent.Census

theorem check_0 : ∀ i : Fin 34, i.val / 3 = 0 → Checked i := by
  decide +kernel

theorem check_1 : ∀ i : Fin 34, i.val / 3 = 1 → Checked i := by
  decide +kernel

theorem check_2 : ∀ i : Fin 34, i.val / 3 = 2 → Checked i := by
  decide +kernel

end ConductorDescent.Census
