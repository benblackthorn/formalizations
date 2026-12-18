module

public import ConductorDescent.Interval.FifteenExhaustion
import ConductorDescent.Interval.TriangleBounds
import ConductorDescent.Interval.ClassMoves
import ConductorDescent.Boundary.Roots

/-!
# Exceptional lifts

Over every odd multiple of fifteen the three displayed
classes exhaust the normalized set. Their fibre counts are therefore
the counts in the whole alphabet.
-/

public section

namespace ConductorDescent

open Boundary Interval.Eight Interval.ClassMoves

private theorem complete_classes {k : ℕ} {X Y M : Set (CyclicPair 8)}
    (incl : {X, Y, M} ⊆ cyclicClasses k 8)
    (cover : normalizedPairs k (CyclicTime 8) = X ∪ Y ∪ M) :
    cyclicClasses k 8 = {X, Y, M} := by
  refine Set.Subset.antisymm ?_ incl
  rintro _ ⟨P, rfl⟩
  have p : P.val ∈ X ∪ Y ∪ M := cover ▸ P.property
  rcases p with (l | r) | m
  · exact .inl (class_eq (incl (by simp)) P (self P) l)
  · exact .inr (.inl (class_eq (incl (by simp)) P (self P) r))
  · exact .inr (.inr (class_eq (incl (by simp)) P (self P) m))

/-- The exceptional lifts. The fibres over the two ternary classes have sizes
one and nine. The extra pairs form one class, with both row conductors fifteen. -/
theorem exceptional_lifts :
  ∃ X Y : Set (CyclicPair 8), TernaryClassesAtEight X Y ∧
    (normalizedPairs 3 (CyclicTime 8)).encard = 384 ∧
    ∀ k : ℕ, 15 ∣ k → Odd k →
      let N := normalizedPairs k (CyclicTime 8)
      let E := N \ normalizedPairs 3 (CyclicTime 8)
      cyclicClasses k 8 = {X, Y, E} ∧ E.encard = 2048 ∧
      (∀ Q ∈ E, rowConductor Q.1 = 15 ∧ rowConductor Q.2 = 15) ∧
      (∀ Q ∈ normalizedPairs 3 (CyclicTime 8), projectAtEight k Q = Q) ∧
      projectAtEight k '' E = Y ∧
      (∀ P ∈ X, {Q ∈ N | projectAtEight k Q = P}.encard = 1) ∧
      (∀ P ∈ Y, {Q ∈ N | projectAtEight k Q = P}.encard = 9) := by
  let ξ := root 15
  have h : IsPrimitiveRoot ξ 15 := root_primitive 15 (by decide)
  obtain ⟨classes, count, tern, all⟩ := three_classes ξ h
  refine ⟨_, _, classes, count, ?_⟩
  intro k dv ko N E
  obtain ⟨incl, _, mixed, size, cond, fixed, image, one, nine, sub, _⟩ := all k dv ko
  have eq : N = normalizedPairs 3 (CyclicTime 8) ∪ Interval.Mixed.orbit ξ := by
    refine Set.Subset.antisymm ?_ sub
    rw [← (normalized_fifteen h).1]
    exact Interval.Triangles.bound_eight ko ((by decide : 3 ∣ 15).trans dv)
  have extra : E = Interval.Mixed.orbit ξ := by
    refine Set.Subset.antisymm ?_ mixed
    intro Q hq
    exact ((Set.ext_iff.mp eq Q).mp hq.1).resolve_left hq.2
  rw [extra, eq]
  exact ⟨complete_classes incl (by rw [← tern]; exact eq), size, cond, fixed, image, one, nine⟩

end ConductorDescent
