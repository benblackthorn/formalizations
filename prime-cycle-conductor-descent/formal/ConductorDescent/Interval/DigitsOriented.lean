module

public import ConductorDescent.Interval.DigitsScale

/-!
# Taking account of the sign of the second slot vector

A negative sign on the letters reverses the lag in the
corresponding difference column. This uses only invariance
of the count under a cyclic shift of each right orbit.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {a b : G → Fin 49} {p : Shape} {ε : Bool}

/-- Reverse the sign of a row if requested. -/
@[expose]
def signed {E : Type} [Neg E] (ε : Bool) (a : G → E) : G → E :=
  fun x => if ε then -a x else a x

private theorem reverse {p : Triple} (h : Uniform (adjoin a) (counts p (-1))) :
    Uniform (adjoin (signed true a)) (counts p 1) := by
  intro j
  have eq := h (-j)
  have test (i : Option G) : adjoin (signed true a) i = j ↔ adjoin a i = -j := by
    cases i <;> simp [adjoin, signed, neg_eq_iff_eq_neg, eq_comm (a := (0 : Fin 49))]
  have same (i t : Fin 7) : -i = -1 * t ↔ i = 1 * t :=
    (by decide : ∀ u v : Fin 7, -u = -1 * v ↔ u = 1 * v) i t
  simpa only [count, test, counts, grade_neg, neg_eq_zero, same] using! eq

variable [Group G]

/-- Change the time lag for the row whose sign was changed. -/
@[expose]
def turn (ε : Bool) : G ≃ G := if ε then Equiv.inv G else Equiv.refl G


theorem signed_column {E : Type} [AddCommGroup E] [DecidableEq E] (a : G → E)
    (ε : Bool) (t : G) (d : E) : column (signed ε a) t d = column a (turn ε t) d := by
  cases ε
  · rfl
  simp only [column, turn, signed, ↓reduceIte, Equiv.inv_apply]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight t)]
  simp [sub_eq_add_neg, add_comm]

/-- A fixed pair of triples with one choice of sign on the second row. -/
structure Oriented (a b : G → Fin 49) (p : Shape) (ε : Bool) : Prop where
  left : Uniform (adjoin a) (counts p.1 1)
  right : Uniform (adjoin b) (counts p.2 1)
  original : Admissible a (signed ε b)

private theorem orient (h : Admissible a b) {u v : Fin 7} (ne : u ≠ 0)
    (sign : v = u ∨ v = -u) (left : Uniform (adjoin a) (counts p.1 u))
    (right : Uniform (adjoin b) (counts p.2 v)) :
    ∃ (c d : G → Fin 49) (ε : Bool), Oriented c d p ε := by
  have pos : u * 1 = u := (by decide : ∀ x : Fin 7, x * 1 = x) u
  have neg : u * -1 = -u := (by decide : ∀ x : Fin 7, x * -1 = -x) u
  have l := Uniform.scale (d := u) (v := 1) (by rwa [pos] : Uniform (adjoin a)
    (counts p.1 (u * 1))) ne
  rcases sign with s | s <;> subst v
  · have r := Uniform.scale (d := u) (v := 1) (by rwa [pos] : Uniform (adjoin b)
      (counts p.2 (u * 1))) ne
    exact ⟨_, _, false, l, r, h.scale ne⟩
  have r := Uniform.scale (d := u) (v := -1) (by rwa [neg] : Uniform (adjoin b)
    (counts p.2 (u * -1))) ne
  exact ⟨_, _, true, l, reverse r, by
    unfold signed
    simpa only [↓reduceIte, neg_neg] using h.scale ne⟩

theorem Admissible.oriented (h : Admissible a b) (n : Fintype.card G = 27)
    (nontrivial : ¬ ∀ x, grade (a x) = 0 ∧ grade (b x) = 0) :
    ∃ p ∈ shapes, p ≠ ((0,0,0), (0,0,0)) ∧
      ∃ (c d : G → Fin 49) (ε : Bool), Oriented c d p ε := by
  obtain ⟨m, left⟩ := h.1
  obtain ⟨r, right⟩ := h.2.1
  obtain ⟨q, hq, u, v, ne, sign, eq⟩ := h.classify n left right
  refine ⟨q, hq, ?_, ?_⟩
  · rintro rfl
    have only : ∀ u i : Fin 7, 0 < counts (0,0,0) u i → i = 0 := by decide
    apply nontrivial
    intro x
    rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨only _ _ (left.used x), only _ _ (right.used x)⟩
  rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact orient h ne sign left right
  exact orient h.swap ne sign right left

end ConductorDescent.Interval.Digits
