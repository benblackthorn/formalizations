module

public import ConductorDescent.Interval.ShapeRules

/-!
# Permuting the slots and reversing a row

Negating the labels of one row reverses all its directed edges.
This and permuting its slots preserve the comparison relation and
the lifting property.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p : ℕ} {a b : Fin 3 → Label k} {E : Type} [AddCommGroup E]

/-- A sign change exchanges the two ends of a directed edge.
Swap the inputs to obtain its other end. -/
@[expose]
def firstEnd (σ : Equiv.Perm (Fin 3)) (s : Bool) (i j : Option (Fin 3)) : Option (Fin 3) :=
  if s then j.map σ else i.map σ

theorem ends_onto (σ : Equiv.Perm (Fin 3)) (s : Bool) (l m) :
    ∃ i j, firstEnd σ s i j = l ∧ firstEnd σ s j i = m := by
  refine ⟨firstEnd σ.symm s l m, firstEnd σ.symm s m l, ?_⟩
  cases s <;> cases l <;> cases m <;> simp [firstEnd]

/-- Change the order of the unmarked slots and optionally reverse the row. -/
@[expose]
def turn (σ : Equiv.Perm (Fin 3)) (s : Bool) (a : Fin 3 → E) :=
  fun i => if s then -a (σ i) else a (σ i)

variable (σ : Equiv.Perm (Fin 3)) (s : Bool)

theorem undo (a : Fin 3 → E) : turn σ.symm s (turn σ s a) = a := by
  funext i
  cases s <;> simp [turn]

theorem turned_gap (a : Fin 3 → E) (i j) :
    gap (turn σ s a) i j = gap a (firstEnd σ s i j) (firstEnd σ s j i) := by
  cases s <;> cases i <;> cases j <;>
    simp [turn, firstEnd, gap, sub_eq_add_neg, add_comm]

private def shift : Edge → Edge :=
  Sum.map (fun e => (firstEnd σ s e.1 e.2, firstEnd σ s e.2 e.1)) id

private theorem shifted (a b : Fin 3 → E) (e : Edge) :
    edge (pair (turn σ s a) b) e = edge (pair a b) (shift σ s e) := by
  rcases e with e | e
  · exact turned_gap σ s a _ _
  rfl

theorem turned_span (h : Spanned p (pair a b)) :
    Spanned p (pair (turn σ s a) b) := by
  obtain ⟨I, _, v, c, ok, eq⟩ := h
  let w := fun i => pair (turn σ s (v i ∘ Sum.inl)) (v i ∘ Sum.inr)
  refine ⟨I, inferInstance, w, c, fun i e f d => ?_, ?_⟩
  · unfold w
    rw [shifted, shifted] at d ⊢
    have vpair : pair (v i ∘ Sum.inl) (v i ∘ Sum.inr) = v i := by
      ext t
      cases t <;> rfl
    rw [vpair]
    exact ok i _ _ d
  rintro (i | i)
  · cases s <;> simp [w, turn, pair, sum_neg_distrib, eq]
  exact eq (Sum.inr i)

end ConductorDescent.Interval.Shape
