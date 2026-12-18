module

public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.EqualConductors
import ConductorDescent.Applications.PowerStability
import ConductorDescent.Applications.RatioOrder
import ConductorDescent.NineMotion.NoShort
import ConductorDescent.NineMotion.Middle.Interior

/-!
# No new pairs on twenty-nine sites beyond the second power of five
-/

public section

namespace ConductorDescent

/-- The normalized sets over all higher powers of five agree. -/
theorem fixed_at_twenty_five :
  ∀ a : ℕ, 2 ≤ a →
    normalizedPairs (5 ^ a) (CyclicTime 29) = normalizedPairs 25 (CyclicTime 29) := by
  exact NineMotion.fixed_of_interior NineMotion.Middle.no_interior

/-- The conductors agree before imposing any condition on the reduced
words. At exponent one use the inclusion of the fifth roots. -/
theorem conductors_at_twenty_nine :
  ∀ a : ℕ, 1 ≤ a → ∀ A B : CyclicTime 29 → ℂ,
    (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 29) →
    rowConductor A = rowConductor B ∧ rowConductor A ∣ 25 ∧
    IsRow 25 A ∧ IsRow 25 B := by
  intro a ha A B h
  obtain ⟨_, _, _, hA, hB, _⟩ := common_power_at_twenty_nine h
  have h25 : (A, B) ∈ normalizedPairs 25 (CyclicTime 29) := by
    rcases ha.eq_or_lt with rfl | hlt
    · exact normalized_subset_of_dvd (by decide : 5 ^ 1 ∣ 25) h
    · rwa [fixed_at_twenty_five a hlt] at h
  exact ⟨hA.trans hB.symm, conductor_dvd_alphabet h25.1.1, h25.1.1, h25.1.2.1⟩

end ConductorDescent
