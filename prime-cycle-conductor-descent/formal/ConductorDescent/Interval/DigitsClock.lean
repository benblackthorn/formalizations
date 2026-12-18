module

public import ConductorDescent.Interval.DigitsView

/-!
# Reading moments from a quotient table

The first moment is a linear equation on the full table of
positions. The equality compares two colours of one grade.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [AddCommGroup Q]
  {a b : G → Fin 49} {p : Shape} {ε : Bool} {π : G →* Multiplicative Q}

/-- Difference of the first moments on the two opposite colour classes. -/
@[expose]
def clock [Fintype Q] (A : Multiplicative Q → Fin 49 → ℕ) (j : Fin 49) : Q :=
  (∑ y, A y j • y.toAdd) - ∑ y, A y (-j) • y.toAdd

private theorem direct [Fintype Q] (π : G →* Multiplicative Q) (a : G → Fin 49)
    (j : Fin 49) :
    (∑ y, table π a y j • y.toAdd) = moment a (fun x => (π x).toAdd) j := by
  rw [moment, ← sum_filter]
  change _ = ∑ x ∈ sites a j, (π x).toAdd
  rw [← sum_fiberwise _ π]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (fun x hx => congrArg Multiplicative.toAdd (mem_filter.mp hx).2), sum_const]
  rfl

private theorem right_moment (π : G →* Multiplicative Q) (a : G → Fin 49) (j : Fin 49) :
    moment (signed true a) (fun x => (π x).toAdd) j =
      -moment a (fun x => (view π true x).toAdd) (-j) := by
  simp [moment, view, signed, neg_eq_iff_eq_neg, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

theorem Oriented.clock_equal [Fintype Q] (h : Oriented a b p ε)
    (π : G →* Multiplicative Q) {j k} (same : grade j = grade k) :
    clock (table π a) j + clock (table (view π ε) b) j =
      clock (table π a) k + clock (table (view π ε) b) k := by
  have aux (l : Fin 49) :
      clock (table π a) l + clock (table (view π ε) b) l =
        first a (signed ε b) (fun x => (π x).toAdd) l := by
    simp only [clock, direct, first]
    cases ε
    · rfl
    rw [right_moment, right_moment, neg_neg]
    abel
  rw [aux, aux, h.original.first_moment π same]

end ConductorDescent.Interval.Digits
