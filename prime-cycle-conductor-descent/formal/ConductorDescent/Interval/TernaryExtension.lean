module

public import ConductorDescent.Statements.EightRows
import ConductorDescent.Interval.ClassMoves
import ConductorDescent.Interval.Counting
import ConductorDescent.Interval.Primary
import Mathlib.Data.Nat.Prime.Basic

/-!
# Ternary classes in a larger odd alphabet

The only common powers on the ternary letters are one and two. Both
remain available in every odd multiple of three. Conversely every move
over that alphabet restricts to a ternary move on a ternary input.
-/

public section

namespace ConductorDescent.Interval.Eight

open ClassMoves

variable {k : ℕ} {P Q : CyclicPair 8}

private theorem restrict_move (dv : 3 ∣ k) (step : CyclicMove k P Q) : CyclicMove 3 P Q := by
  rcases step with h | h | ⟨m, cop, eq⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨m, cop.of_dvd_right dv, eq⟩))
  · exact .inr (.inr (.inr h))

private theorem extend_move (ko : Odd k) (hp : P ∈ normalizedPairs 3 (CyclicTime 8))
    (step : CyclicMove 3 P Q) : CyclicMove k P Q := by
  rcases step with h | h | ⟨m, cop, rfl⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · have nd := (Nat.prime_three.coprime_iff_not_dvd).mp cop.symm
    have unit : (m % 3).Coprime k := by
      rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with e | e
      · rw [e]; exact Nat.coprime_one_left _
      · rw [e]; exact Nat.coprime_two_left.mpr ko
    have same {z : ℂ} (hz : z ∈ roots 3) : z ^ m = z ^ (m % 3) :=
      (pow_eq_pow_of_modEq (Nat.mod_modEq m 3) hz).symm
    exact .inr (.inr (.inl ⟨m % 3, unit, Prod.ext (funext fun x => same (hp.1.1 x))
      (funext fun x => same (hp.1.2.1 x))⟩))
  · exact .inr (.inr (.inr h))

/-- A ternary orbit stays exactly one whole orbit in the larger alphabet. -/
private theorem ternary_class (ko : Odd k) (dv : 3 ∣ k)
    (P : ↥(normalizedPairs 3 (CyclicTime 8))) :
    cyclicClass k ⟨_, normalized_mono dv P.2⟩ = cyclicClass 3 P := by
  apply Set.Subset.antisymm
  · refine class_subset ko.pos (self P) ?_
    exact fun _ _ hit _ step => advance (by decide) (by decide) hit (restrict_move dv step)
  · refine class_subset (by decide) (self ⟨_, normalized_mono dv P.2⟩) ?_
    exact fun _ h hit _ step => advance ko.pos (by decide) hit (extend_move ko h step)

/-- A whole ternary class is a whole class in any larger odd multiple of three. -/
theorem ternary_class_mem (ko : Odd k) (dv : 3 ∣ k) {X : Set (CyclicPair 8)}
    (hx : X ∈ cyclicClasses 3 8) : X ∈ cyclicClasses k 8 := by
  obtain ⟨P, rfl⟩ := hx
  exact ⟨_, ternary_class ko dv P⟩

/-- Membership in a class entails normalization. -/
theorem normalized_of_class {X : Set (CyclicPair 8)} (hx : X ∈ cyclicClasses k 8) :
    X ⊆ normalizedPairs k (CyclicTime 8) := by
  obtain ⟨P, rfl⟩ := hx
  exact fun _ h => normalized h

/-- Two classes with unequal cardinalities are disjoint. -/
theorem disjoint_classes {X Y : Set (CyclicPair 8)} (hx : X ∈ cyclicClasses k 8)
    (hy : Y ∈ cyclicClasses k 8) (diff : X.encard ≠ Y.encard) : Disjoint X Y := by
  obtain ⟨P, rfl⟩ := hx
  obtain ⟨Q, rfl⟩ := hy
  apply Set.disjoint_left.mpr
  intro R left right
  let r : ↥(normalizedPairs k (CyclicTime 8)) := ⟨R, normalized left⟩
  exact diff (congrArg Set.encard ((same_class P r left).symm.trans (same_class Q r right)))

/-- The primary projection is the identity on every ternary pair, including
when the larger alphabet contains ninth roots. -/
theorem ternary_fixed (hk : 0 < k) (dv : 3 ∣ k) (P : CyclicPair 8)
    (hp : P ∈ normalizedPairs 3 (CyclicTime 8)) : projectAtEight k P = P := by
  obtain ⟨_, _, _, _, _, _, _, _, fix, _⟩ :=
    projection_preserves_cycles.{0} k 3 hk Nat.prime_three dv
  exact Prod.ext (funext fun x => fix _ (hp.1.1 x)) (funext fun x => fix _ (hp.1.2.1 x))

end ConductorDescent.Interval.Eight
