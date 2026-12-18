module

public import ConductorDescent.Interval.MixedTable

/-!
# Fifth-root labels above a fixed ternary row

The two sites of colour zero are at zero and four. Their labels, together
with the correction, give a triple. In each other colour the same triple
can occur in any order. There are six orders, including coincident labels.
-/

public section

namespace ConductorDescent.Interval.Fifteen

open Ternary

/-- The fifth-root labels of a row. -/
abbrev Labels := Fin 8 → Fin 5

/-- The three printed ternary words, in order. -/
@[expose]
def pattern (s : Fin 3) : Word := ![first, second, repeated] s

/-- The six permutations of the two base labels and the correction. -/
@[expose]
def triple (a b : Fin 5) (i : Fin 6) : Fin 3 → Fin 5 :=
  ![![0, a, b], ![0, b, a], ![a, 0, b], ![a, b, 0], ![b, 0, a], ![b, a, 0]] i

/-- Fill the two nonzero ternary colour classes from the two permutations. -/
@[expose]
def fill (s : Fin 3) (a b : Fin 5) (i j : Fin 6) : Labels :=
  let x := triple a b i
  let y := triple a b j
  ![![a, x 0, x 1, x 2, b, y 0, y 1, y 2],
    ![a, x 0, y 0, x 1, b, y 1, x 2, y 2],
    ![a, x 0, x 1, y 0, b, y 1, y 2, x 2]] s

/-- A possible assignment of the labels above the indicated ternary pattern. -/
@[expose]
def Filled (s : Fin 3) (U : Labels) : Prop := ∃ a b i j, U = fill s a b i j

/-- Multiply every fifth-root label by the same residue. -/
@[expose]
def scale (m : Fin 5) (U : Labels) : Labels := fun x => U x * m

/-- The fifth-root labels of an entry of the mixed table. -/
@[expose]
def mixed (b : Bool) (j : Fin 4) : Labels :=
  fun x => ⟨(Mixed.code b j x).val % 5, Nat.mod_lt _ (by decide)⟩

/-- Scaling permutes the possible fillings, with collapse also allowed. -/
theorem Filled.scale {s : Fin 3} {U : Labels} (h : Filled s U) (m : Fin 5) :
    Filled s (scale m U) := by
  obtain ⟨a, b, i, j, rfl⟩ := h
  have perm (l : Fin 6) : (fun x => triple a b l x * m) = triple (a * m) (b * m) l := by
    funext x
    fin_cases l <;> fin_cases x <;> first | rfl | exact zero_mul m
  refine ⟨a * m, b * m, i, j, ?_⟩
  unfold fill
  rw [← perm, ← perm]
  funext x
  fin_cases s <;> fin_cases x <;> rfl

end ConductorDescent.Interval.Fifteen
