module

public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.AlphabetReduction

/-!
# Inclusion of alphabets and equality of classes

Divisibility gives the upward inclusion. At every positive power of
five the same unit powers act on the normalized fifth-root pairs.
-/

public section

namespace ConductorDescent

/-- Passing to a multiple of the alphabet order preserves normalization. -/
theorem normalized_subset_of_dvd {G : Type*} [Group G] [Fintype G] {k m : ℕ}
    (h : k ∣ m) : normalizedPairs k G ⊆ normalizedPairs m G :=
  fun _ hw => ⟨legendrePairs_subset_of_dvd h hw.1, hw.2⟩

/-- Equal normalized sets over these two alphabets have exactly the same
equivalence classes. A power is coprime to five precisely when it is coprime
to the larger order. -/
theorem classes_of_stability {a n : ℕ} [NeZero n] (ha : 1 ≤ a)
    (hs : normalizedPairs (5 ^ a) (CyclicTime n) = normalizedPairs 5 (CyclicTime n)) :
    cyclicClasses (5 ^ a) n = cyclicClasses 5 n := by
  have hm : CyclicMove (n := n) (5 ^ a) = CyclicMove 5 := by
    funext P Q
    simp only [CyclicMove, Nat.coprime_pow_right_iff ha]
  unfold cyclicClasses cyclicClass
  rw [hs, hm]

end ConductorDescent
