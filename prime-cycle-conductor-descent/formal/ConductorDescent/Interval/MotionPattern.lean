module

public import ConductorDescent.Interval.MotionPrimitive
public import ConductorDescent.Interval.MotionReturn
import ConductorDescent.Interval.PrimitivePatterns
import ConductorDescent.Interval.Patterns
import ConductorDescent.Interval.SlotCoordinates

/-!
# Primitive comparison vectors at the base point

A reduced vector has an entry of magnitude one. All the entries
belong to the set {−1, 0, 1}.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G]
  {S T : Slots p (Fin 3) G} {x : Place → Label k} {z : Place → ℤ}

theorem Starting.pattern (s : Starting S T x)
    (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (ok : Fits x z) (r : Reduced z) : HeightPattern (z ∘ Sum.inl) (z ∘ Sum.inr) :=
  ((primitive_patterns p G pp lo n ft _ _ _ _ (S.lifting _) (T.lifting _)
    (fun d l u => r d (Sum.rec l u))).mp (s.moves z ok)).1

theorem Starting.success (s : Starting S T x)
    (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (ok : Fits x z) (r : Reduced z) :
    ((S.letter, T.letter), heights S T z) ∈ successfulAssignments p G := by
  have left := S.lifting (z ∘ Sum.inl)
  have right := T.lifting (z ∘ Sum.inr)
  have h := (primitive_patterns p G pp lo n ft _ _ _ _ left right
    (fun d l u => r d (Sum.rec l u))).mp (s.moves z ok)
  exact (success_iff_one pp s.member left right h.1).mpr h.2

private def Step (t : Fin 3 → ℤ) : Prop := ∃ i, t i = 1 ∨ t i = -1

private theorem back {a b} (m : MatchesTriple a b) (h : Step b) : Step a := by
  obtain ⟨σ, rfl | rfl⟩ := m
  · obtain ⟨i, hi⟩ := h
    exact ⟨σ.symm i, by simpa using hi⟩
  obtain ⟨i, hi⟩ := h
  refine ⟨σ.symm i, ?_⟩
  simp only [Pi.neg_apply, Function.comp_apply, Equiv.apply_symm_apply]
  omega

theorem step (h : HeightPattern (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    ∃ j, z j = 1 ∨ z j = -1 := by
  obtain ⟨i, hi⟩ := back h.1 ⟨0, .inl rfl⟩
  exact ⟨.inl i, hi⟩

theorem short (h : ((S.letter, T.letter), heights S T z) ∈ successfulAssignments p G)
    (j : Place) : -1 ≤ z j ∧ z j ≤ 1 := by
  let w : Phase p := ⟨1, one_pow p⟩
  rcases j with j | j
  · simpa [heights, Slots.lift, Slots.slot_place] using (assignment_bounds h (S.place j w)).1
  simpa [heights, Slots.lift, Slots.slot_place] using (assignment_bounds h (T.place j w)).2

end ConductorDescent.Interval.Motion
