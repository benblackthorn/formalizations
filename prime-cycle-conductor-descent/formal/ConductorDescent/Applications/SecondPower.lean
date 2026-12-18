module

public import ConductorDescent.Applications.PrimeAlphabets
import ConductorDescent.Applications.PlaneExclusion
import ConductorDescent.Applications.SharpCriterion

/-!
# Reducing the length-24 tests to prime multipliers

The comparison on the plane excludes the remaining obstruction
over the 125th roots once the alphabet descends at order 25.
-/

public section

namespace ConductorDescent

private theorem lower_third
    (hb : normalizedPairs 25 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24)) :
    normalizedPairs 125 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24) := by
  rintro ⟨A, B⟩ hp
  by_contra hn
  obtain ⟨u, v, f, g, hu, hf⟩ := impure_digits hb hp hn
  exact Plane.exclusion u v hu f g hf

/-- It suffices to test the alphabets of order five times a prime up to 53. -/
theorem bounded_of_primes (h : ∀ q : ℕ, q.Prime → q ≤ 53 → PureAt q) :
    BoundedPentagons (CyclicTime 24) 5 := by
  refine bounded_of_prime_tests ?_ (fun q hq hl _ => h q hq hl)
  have hb : normalizedPairs 25 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24) := by
    rintro ⟨A, B⟩ hp
    have hs := split_of_normalized (r := 5) (n := 1) (by simp [CyclicTime]) hp
    obtain ⟨ha, hb⟩ := h 5 Nat.prime_five (by decide) _ _ hs hp.1.1 hp.1.2.1
    exact hs.normalized ha hb
  intro A B hp ha hb'
  have ht := lower_third hb (hp.normalized ha hb')
  exact ⟨ht.1.1, ht.1.2.1⟩

end ConductorDescent
