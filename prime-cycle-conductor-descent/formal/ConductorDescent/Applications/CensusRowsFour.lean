module

public import ConductorDescent.Applications.CensusTable

/-!
# Literal checks on pairs 28 through 34

The row and lag counts, the half-turn and both statistics are
evaluated by the kernel in groups of at most three pairs.
-/

public section

namespace ConductorDescent.Census

theorem check_9 : ∀ i : Fin 34, i.val / 3 = 9 → Checked i := by
  decide +kernel

theorem check_10 : ∀ i : Fin 34, i.val / 3 = 10 → Checked i := by
  decide +kernel

theorem check_11 : ∀ i : Fin 34, i.val / 3 = 11 → Checked i := by
  decide +kernel

end ConductorDescent.Census
