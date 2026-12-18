module

public import ConductorDescent.Applications.IntegerMotion
public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.MotionAnchor
import ConductorDescent.Applications.MotionEscape
import ConductorDescent.Applications.EqualConductors
import ConductorDescent.Applications.PowerStability
import ConductorDescent.Applications.FiniteAlphabets
import ConductorDescent.Applications.ConductorCriterion

/-!
# A dichotomy for conductors at length twenty-nine

A failure to stabilize at twenty-five forces a bounded active
motion through a small alphabet. Conversely, either such motion
produces every later power of five as an exact conductor.
-/

public section

namespace ConductorDescent

open Motion

private theorem first_failure (h : ¬StableFrom 2) :
    ∃ A B : CyclicTime 29 → ℂ,
      (A, B) ∈ normalizedPairs 125 (CyclicTime 29) ∧ rowConductor A = 125 := by
  by_contra! hx
  apply h
  rw [fixed_iff_bounded]
  rintro ⟨A, B⟩ hp
  obtain ⟨b, _, hb, hc, _, hm⟩ := common_power_at_twenty_nine (a := 3) hp
  have hl : b ≤ 2 := by
    by_contra! he
    obtain rfl : b = 3 := by omega
    exact hx A B hp hc
  exact normalized_subset_of_dvd (Nat.pow_dvd_pow 5 hl) hm

theorem failure_iff_motion :
    ¬StableFrom 2 ↔ Mobile 5 12 ∨ Mobile 25 2 := by
  constructor
  · intro h
    obtain ⟨A, B, hp, hc⟩ := first_failure h
    exact mobile_of_exact hp hc
  rintro (hm | hm) hs
  · obtain ⟨A, B, hp, hc⟩ := hm.arbitrary (by decide) 0
    exact fixed_iff_no_higher_power.mp hs 3 (by decide) A B hp hc
  obtain ⟨A, B, hp, hc⟩ := hm.arbitrary (by decide) 0
  exact fixed_iff_no_higher_power.mp hs 3 (by decide) A B hp hc

theorem conductor_dichotomy : StableFrom 2 ∨
    ∀ a : ℕ, 3 ≤ a → ∃ A B : CyclicTime 29 → ℂ,
      (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 29) ∧ rowConductor A = 5 ^ a := by
  by_cases h : StableFrom 2
  · exact Or.inl h
  refine Or.inr (fun a ha => ?_)
  rw [← Nat.sub_add_cancel ha]
  rcases failure_iff_motion.mp h with hm | hm <;> exact hm.arbitrary (by decide) _

end ConductorDescent
