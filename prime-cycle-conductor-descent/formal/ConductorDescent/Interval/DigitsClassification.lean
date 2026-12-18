module

public import ConductorDescent.Interval.DigitsShapes
public import ConductorDescent.Interval.DigitsFilter

/-!
# Enumeration of two four-slot rows

Check the incidence and mask implications on the full square
of the list of multiplicity vectors, then decode the witness
for either row order.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49}
  {m r : Fin 7 → ℕ}

private def factors : List (Fin 7) := [1, 2, 3, 4, 5, 6]

private def oriented (i j : ℕ) (p : Shape) (u : Fin 7) : Bool :=
  decide (i = code (counts p.1 u)) &&
    (decide (j = code (counts p.2 u)) || decide (j = code (counts p.2 (-u))))

private def appears (i j : ℕ) : Bool :=
  shapes.any fun p => factors.any fun u => oriented i j p u || oriented j i p u

private theorem check :
    (rows.all fun l => rows.all fun r => !passes l r || appears (code l) (code r)) = true := by
  decide +kernel

theorem Admissible.classify (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r) :
    ∃ p ∈ shapes, Matches m r p := by
  have l := left.four n
  have s := right.four n
  have ok := List.all_eq_true.mp (List.all_eq_true.mp check m l.mem) r s.mem
  rw [h.passes n left right, Bool.not_true, Bool.false_or] at ok
  obtain ⟨p, hp, valid⟩ := List.any_eq_true.mp ok
  obtain ⟨u, hu, matched⟩ := List.any_eq_true.mp valid
  have ne : u ≠ 0 := fun e => (by decide : (0 : Fin 7) ∉ factors) (e ▸ hu)
  refine ⟨p, hp, u, ?_⟩
  simp only [oriented, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at matched
  rcases matched with ⟨lm, rm | rm⟩ | ⟨rm, lm | lm⟩
  · exact ⟨u, ne, .inl rfl, .inl ⟨l.decode lm, s.decode rm⟩⟩
  · exact ⟨-u, ne, .inr rfl, .inl ⟨l.decode lm, s.decode rm⟩⟩
  · exact ⟨u, ne, .inl rfl, .inr ⟨s.decode rm, l.decode lm⟩⟩
  exact ⟨-u, ne, .inr rfl, .inr ⟨s.decode rm, l.decode lm⟩⟩

end ConductorDescent.Interval.Digits
