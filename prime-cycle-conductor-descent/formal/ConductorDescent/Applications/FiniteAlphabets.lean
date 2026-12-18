module

public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.ThirdPower

/-!
# Finite alphabet reduction at length twenty-nine

Inclusion at the third power suffices for all higher powers.
-/

public section

namespace ConductorDescent

/-- Stabilization through every higher power is equivalent to stabilization
at the third power. The implication from this finite test uses a new
pair in a moving family, without assuming the exclusion of such families. -/
theorem fixed_iff_bounded : StableFrom 2 ↔
    normalizedPairs 125 (CyclicTime 29) ⊆ normalizedPairs 25 (CyclicTime 29) := by
  constructor
  · intro h
    exact (h 3 (by decide)).subset
  intro hb a ha
  exact third_power_twenty_nine hb ha

end ConductorDescent
