module

public import ConductorDescent.Interval.ShapeIncidence

/-!
# Symmetries of the tests after the rank reduction

Permute the unmarked slots of either row and optionally negate that
whole row. These changes preserve all incidence tests and allow any
resulting representation to be pulled back.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q : ℕ} {a b : Fin 3 → Label k} {σ : Equiv.Perm (Fin 3)} {s : Bool}

private theorem reverse {i j l m} (h : Double a b i j l m) : Double b a l m i j := by
  obtain ⟨nz, eq, x, y⟩ := h
  unfold Double
  rw [eq]
  exact ⟨nz, rfl, y, x⟩

private theorem both {i j l m} (h : Double (turn σ s a) b i j l m) :
    Double a b (if s then σ j else σ i) (if s then σ i else σ j) l m := by
  obtain ⟨nz, eq, x, y⟩ := h
  have e : a (if s then σ j else σ i) - a (if s then σ i else σ j) =
      turn σ s a i - turn σ s a j := by
    cases s
    · rfl
    exact (turned_gap σ true a (some i) (some j)).symm
  unfold Double
  rw [e]
  exact ⟨nz, eq, mapped x, y⟩

theorem Failure.turn_left (h : Failure p q a b) (σ : Equiv.Perm (Fin 3)) (s : Bool) :
    Failure p q (turn σ s a) b := by
  refine ⟨h.paired.move (σ.sumCongr (Equiv.refl _)) ?_, ?_, ?_,
    ⟨fun _ _ t => h.left.single _ _ (single_left t),
      fun lo _ _ _ t => h.left.chain lo _ _ _ (chain_left t),
      fun lo _ _ _ _ t => h.left.double lo _ _ _ _ (both t)⟩,
    ⟨?_, ?_, fun lo _ _ _ _ t => h.left.double lo _ _ _ _ (both (reverse t))⟩, ?_⟩
  · rintro (i | i)
    · cases s
      · exact Same.refl _
      exact Same.neg _
    exact Same.refl _
  · rintro (i | i)
    · obtain ⟨u, hu⟩ := h.lift (.inl (σ i))
      cases s
      · exact ⟨u, hu⟩
      exact ⟨-u, (smul_neg _ _).trans (congrArg Neg.neg hu)⟩
    exact h.lift (.inr i)
  · rintro (i | i)
    · have e : q • a (σ i) = 0 := h.killed (.inl (σ i))
      cases s <;> simp [turn, pair, e]
    exact h.killed (.inr i)
  · rintro i j ⟨nz, one, none⟩
    exact h.right.single i j ⟨nz, one, missing none⟩
  · rintro lo i j t ⟨nz, eq, two, none⟩
    exact h.right.chain lo i j t ⟨nz, eq, two, missing none⟩
  intro span
  have old := turned_span σ.symm s span
  rw [undo] at old
  exact h.bad old

theorem Failure.turn_right (h : Failure p q a b) (σ : Equiv.Perm (Fin 3)) (s : Bool) :
    Failure p q a (turn σ s b) :=
  (h.swap.turn_left σ s).swap

end ConductorDescent.Interval.Shape
