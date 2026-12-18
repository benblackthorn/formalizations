module

public import ConductorDescent.Applications.CensusTable

/-!
# Literal checks on pairs 10 through 18

The row and lag counts, the half-turn and both statistics are
evaluated by the kernel in groups of at most three pairs.
-/

public section

namespace ConductorDescent.Census

theorem check_3 : ∀ i : Fin 34, i.val / 3 = 3 → Checked i := by
  decide +kernel

theorem check_4 : ∀ i : Fin 34, i.val / 3 = 4 → Checked i := by
  decide +kernel

theorem check_5 : ∀ i : Fin 34, i.val / 3 = 5 → Checked i := by
  decide +kernel

end ConductorDescent.Census
