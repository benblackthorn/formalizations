module

public import ConductorDescent.SmallNorm.TenNumbers

/-!
# Two pentagons in different cosets

For each of the 126 partitions the crossing check either rules out
a match immediately or prescribes a lag table for all cyclic orders.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

theorem exterior_pentagons : ∀ r, LeftTest (paired 21) r := by
  intro r
  fin_cases r <;> unfold LeftTest <;> decide +kernel

end ConductorDescent.SmallNorm.Time.Ten
