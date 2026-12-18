module

public import ConductorDescent.Interval.ThirdTally

/-!
# Testing marked incidences on population triples

There are three possible origins in each comparison. At a
single colour the first moment fixes their relative
position for all seven colours at once.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Reverse the last two entries, or preserve their order. -/
@[expose]
def flip (rev : Bool) (x : Nine.Triple) : Nine.Triple :=
  if rev then (x.1,x.2.2,x.2.1) else x

/-- The two triples are related by the required isometry. -/
@[expose]
def aligned (x y : Nine.Triple) (rev : Bool) : Bool :=
  decide (x = flip rev y ∨ x = flip rev (Nine.shift y) ∨
    x = flip rev (Nine.shift (Nine.shift y)))

variable {A B : Grid} {D E : Strip} {p q : Digits.Triple} {i j : Fin 7}

private theorem moved (h : Linked D E i j false) :
    aligned (triple D i 1) (triple E j 1) false := by
  obtain ⟨s, eq⟩ := h
  have step (v : Fin 3) :
      D (Multiplicative.ofAdd v) i = E (Multiplicative.ofAdd (s + v)) j := by
    simpa [sub_eq_add_neg] using eq (Multiplicative.ofAdd v)
  unfold aligned
  apply decide_eq_true
  fin_cases s
  · exact .inl (Prod.ext (step 0) (Prod.ext (step 1) (step 2)))
  · exact .inr (.inl (Prod.ext (step 0) (Prod.ext (step 1) (step 2))))
  exact .inr (.inr (Prod.ext (step 0) (Prod.ext (step 1) (step 2))))

private theorem mirrored (h : Linked D E i j true) :
    aligned (triple D i 1) (triple E j 1) true := by
  obtain ⟨s, eq⟩ := h
  have step (v : Fin 3) :
      D (Multiplicative.ofAdd v) i = E (Multiplicative.ofAdd (s - v)) j :=
    eq (Multiplicative.ofAdd v)
  unfold aligned
  apply decide_eq_true
  fin_cases s
  · exact .inl (Prod.ext (step 0) (Prod.ext (step 1) (step 2)))
  · exact .inr (.inl (Prod.ext (step 0) (Prod.ext (step 1) (step 2))))
  exact .inr (.inr (Prod.ext (step 0) (Prod.ext (step 1) (step 2))))

/-- Tests when one or both marked incidences come from the first row. -/
@[expose]
def compare (p q : Digits.Triple) (x y : Row) (i : Fin 7) : Bool :=
  let m := counts p 1
  let r := counts q 1
  let l := select p x
  let t := select q y
  (!decide (m i = 2 ∧ m (-i) = 0 ∧ r i = 0 ∧ r (-i) = 0) || aligned (l i) (l i) true) &&
  (!decide (m i = 1 ∧ m (-i) = 1 ∧ r i = 0 ∧ r (-i) = 0) || aligned (l i) (l (-i)) false) &&
  (!decide (m i = 1 ∧ m (-i) = 0 ∧ r i = 1 ∧ r (-i) = 0) || aligned (l i) (t i) true) &&
  (!decide (m i = 1 ∧ m (-i) = 0 ∧ r i = 0 ∧ r (-i) = 1) || aligned (l i) (t (-i)) false)

/-- Test the six choices of nonzero grade. -/
@[expose]
def compatible (p q : Digits.Triple) (x y : Row) : Bool :=
  [1,2,3,4,5,6].all (compare p q x y)

theorem compatible_read (t : Timed A B) (a : Frame 9 (counts p 1) A D)
    (b : Frame 9 (counts q 1) B E) (v : Valid p) (w : Valid q) :
    compatible p q (read D p) (read E q) := by
  refine List.all_eq_true.mpr fun d hd => ?_
  have nz : d ≠ 0 := by
    intro e
    exact (by decide : (0 : Fin 7) ∉ [1,2,3,4,5,6]) (e ▸ hd)
  have neg (u : Prop) [Decidable u] : ((!decide u) = true) ↔ ¬ u := by simp
  simp only [compare, select_read a v, select_read b w, Bool.and_eq_true, Bool.or_eq_true,
    neg, ← imp_iff_not_or]
  exact ⟨⟨⟨fun ⟨l,z,u,t'⟩ => mirrored (t.doubled a b nz l z u t'),
    fun ⟨l,z,u,t'⟩ => moved (t.across a b nz l z u t')⟩,
    fun ⟨l,z,u,t'⟩ => mirrored (t.together a b nz l z u t')⟩,
    fun ⟨l,z,u,t'⟩ => moved (t.separate a b nz l z u t')⟩

end ConductorDescent.Interval.Third
