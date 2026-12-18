module

public import ConductorDescent.Interval.AtomMinimal

/-!
# How translates of a smallest minimizer intersect

If the intersection contains two points, apply minimality first to
the intersection and then to the union. Both increases must be minimal.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {G : Type u} [CommGroup G] [Fintype G] {B S T : Finset G}

theorem Minimal.translate (h : Minimal B T) (x : G) : Minimal B (T * {x}) := by
  have eq : (T * {x} * B).card = (T * B).card := by rw [mul_right_comm, card_mul_singleton]
  refine ⟨?_, fun S s => ?_, fun S s e => ?_⟩
  · rw [Admissible, card_mul_singleton, eq]
    exact h.admissible
  · rw [card_mul_singleton, eq]
    exact h.lower S s
  rw [card_mul_singleton, eq] at e
  rw [card_mul_singleton]
  exact h.size S s e

omit [Fintype G] in
private theorem submodular (S T B : Finset G) :
    ((S ∪ T) * B).card + ((S ∩ T) * B).card ≤ (S * B).card + (T * B).card := by
  rw [union_mul, ← card_union_add_card_inter (S * B) (T * B)]
  exact Nat.add_le_add_left (card_le_card (inter_mul_subset (s₁ := S) (s₂ := T) (t := B))) _

theorem Minimal.meeting (h : Minimal B T) (g : Minimal B S) (large : 2 ≤ (T ∩ S).card) :
    T = S := by
  have same : T.card = S.card :=
    le_antisymm (h.size S g.admissible (g.lower T h.admissible))
      (g.size T h.admissible (h.lower S g.admissible))
  have left := h.lower S g.admissible
  have right := g.lower T h.admissible
  have out := h.outside
  have good : Admissible B (T ∩ S) := by
    have sub : ((T ∩ S) * B).card ≤ (T * B).card :=
      card_le_card (mul_subset_mul_right inter_subset_left)
    exact ⟨large, (Nat.add_le_add_right sub _).trans h.admissible.2⟩
  have bound := submodular T S B
  have low := h.lower _ good
  have masses := card_union_add_card_inter T S
  have small := h.admissible.1.trans (card_le_card (subset_union_left (s₂ := S)))
  have low' := h.lower (T ∪ S) ⟨by omega, by omega⟩
  have eq := h.size _ good (by omega)
  exact (eq_of_subset_of_card_le inter_subset_left eq).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

theorem Minimal.sparse (h : Minimal B T) (x y : G) (ne : T * {x} ≠ T * {y}) :
    (T * {x} ∩ (T * {y})).card ≤ 1 := by
  by_contra! big
  exact ne ((h.translate x).meeting (h.translate y) big)

end ConductorDescent.Interval.Atom
