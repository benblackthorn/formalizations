module

public import ConductorDescent.Interval.MixedClasses
import ConductorDescent.Interval.FifteenAlignment
import ConductorDescent.Interval.FifteenRepresentatives
import ConductorDescent.Interval.TernaryClasses
import ConductorDescent.Interval.ClassMoves

/-!
# Exhaustion of the fifteenth-root alphabet at order eight

Alignment produces a representative of every normalized class to
which one of the two lift tests applies. Thus the mixed orbit accounts
for the full difference between the normalized sets at fifteen and
at three.
-/

public section

namespace ConductorDescent.Interval.Eight

open ClassMoves Ternary Mixed

/-- A common member identifies two normalized classes. -/
theorem class_eq {k : ℕ} {X : Set (CyclicPair 8)} (hx : X ∈ cyclicClasses k 8)
    (P : ↥(normalizedPairs k (CyclicTime 8))) {Q : CyclicPair 8}
    (hq : Q ∈ cyclicClass k P) (hit : Q ∈ X) : cyclicClass k P = X := by
  obtain ⟨R, rfl⟩ := hx
  let S : ↥(normalizedPairs k (CyclicTime 8)) := ⟨Q, ClassMoves.normalized hq⟩
  exact (same_class P S hq).symm.trans (same_class R S hit)

/-- Every class over the fifteenth roots is one of the three listed classes. -/
theorem classes_fifteen {ξ : ℂ} (h : IsPrimitiveRoot ξ 15) :
    cyclicClasses 15 8 = {small (ξ ^ 5), large (ξ ^ 5), orbit ξ} := by
  have incl := ((three_classes ξ h).2.2.2 15 (dvd_refl _) (by decide)).1
  have small_mem := incl (show small (ξ ^ 5) ∈ {small (ξ ^ 5), large (ξ ^ 5), orbit ξ} by simp)
  have large_mem := incl (show large (ξ ^ 5) ∈ {small (ξ ^ 5), large (ξ ^ 5), orbit ξ} by simp)
  have extra_mem := incl (show orbit ξ ∈ {small (ξ ^ 5), large (ξ ^ 5), orbit ξ} by simp)
  obtain ⟨_, l, r⟩ := class_table (h.pow (by decide) rfl : IsPrimitiveRoot (ξ ^ 5) 3)
  refine Set.Subset.antisymm ?_ incl
  rintro _ ⟨P, rfl⟩
  obtain ⟨Q, hq, left | right⟩ := Fifteen.align h P
  · have he := Fifteen.small_lift h (ClassMoves.normalized hq) left
    exact .inl (class_eq small_mem P hq (he.symm ▸ l))
  · rcases Fifteen.large_lift h (ClassMoves.normalized hq) right with he | hit
    · exact .inr (.inl (class_eq large_mem P hq (he.symm ▸ r)))
    · exact .inr (.inr (class_eq extra_mem P hq hit))

/-- There are exactly 2432 normalized ordered pairs over the fifteenth roots.
The mixed table gives every pair beyond the ternary alphabet. -/
theorem normalized_fifteen {ξ : ℂ} (h : IsPrimitiveRoot ξ 15) :
    normalizedPairs 15 (CyclicTime 8) = normalizedPairs 3 (CyclicTime 8) ∪ orbit ξ ∧
    (normalizedPairs 15 (CyclicTime 8)).encard = 2432 := by
  obtain ⟨_, _, tern, all⟩ := three_classes ξ h
  obtain ⟨_, _, _, _, _, _, _, _, _, sub, size, _⟩ := all 15 (dvd_refl _) (by decide)
  have eq : normalizedPairs 15 (CyclicTime 8) = normalizedPairs 3 (CyclicTime 8) ∪ orbit ξ := by
    refine Set.Subset.antisymm ?_ sub
    intro P hp
    have mem : cyclicClass 15 ⟨P, hp⟩ ∈ cyclicClasses 15 8 := ⟨_, rfl⟩
    rw [classes_fifteen h] at mem
    have hit := self (k := 15) (n := 8) ⟨P, hp⟩
    rw [tern]
    rcases mem with left | right | extra
    · exact .inl (.inl (left ▸ hit))
    · exact .inl (.inr (right ▸ hit))
    · exact .inr ((Set.mem_singleton_iff.mp extra) ▸ hit)
  exact ⟨eq, by rw [eq, size]⟩

end ConductorDescent.Interval.Eight
