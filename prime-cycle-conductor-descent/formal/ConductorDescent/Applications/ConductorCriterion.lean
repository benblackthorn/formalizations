module

public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.EqualConductors
import ConductorDescent.Applications.PowerStability
import ConductorDescent.Applications.RatioOrder

/-!
# Expressing stability by the row conductors
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ}

/-- The normalized pair lies in another positive-order alphabet precisely
when the common ratio conductor divides the new alphabet order. -/
theorem membership_iff_conductor {a m : ℕ} [NeZero m]
    (h : (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 29)) :
    (A, B) ∈ normalizedPairs m (CyclicTime 29) ↔ rowConductor A ∣ m := by
  refine ⟨fun hm => conductor_dvd_alphabet hm.1.1, ?_⟩
  obtain ⟨b, _, _, ha, _, hb⟩ := common_power_at_twenty_nine h
  rw [ha]
  exact fun hd => normalized_subset_of_dvd hd hb

private theorem at_twenty_five (hs : StableFrom 2) {a : ℕ}
    (h : (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 29)) :
    (A, B) ∈ normalizedPairs 25 (CyclicTime 29) := by
  by_cases ha : 2 ≤ a
  · rwa [hs a ha] at h
  · exact normalized_subset_of_dvd (Nat.pow_dvd_pow 5 (show a ≤ 2 by omega)) h

/-- Stabilization over 25 is exactly the exclusion of any common exact power
strictly above 25. -/
theorem fixed_iff_no_higher_power : StableFrom 2 ↔
    ∀ b : ℕ, 3 ≤ b → ∀ U V : CyclicTime 29 → ℂ,
      (U, V) ∈ normalizedPairs (5 ^ b) (CyclicTime 29) → rowConductor U ≠ 5 ^ b := by
  constructor
  · intro hs b hb U V h hu
    have hd := (membership_iff_conductor h).mp (at_twenty_five hs h)
    rw [hu] at hd
    have hl := Nat.le_of_dvd (by decide : 0 < 25) hd
    exact (not_lt_of_ge hl) (pow_lt_pow_right₀ (by decide : 1 < (5 : ℕ)) (show 2 < b from hb))
  intro hx a ha
  refine Set.Subset.antisymm ?_ (normalized_subset_of_dvd (Nat.pow_dvd_pow 5 ha))
  rintro ⟨U, V⟩ h
  obtain ⟨b, _, _, hu, _, hb⟩ := common_power_at_twenty_nine h
  have hl : b ≤ 2 := by
    by_contra! hg
    exact hx b hg U V hb hu
  exact normalized_subset_of_dvd (Nat.pow_dvd_pow 5 hl) hb

end ConductorDescent
