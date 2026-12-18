module

public import ConductorDescent.Interval.ThirdGenerate

/-!
# The arithmetic of the column tests

A scalar product of two triples counts the pairs at one
displacement. The support requirement is carried alongside
each such product.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Cyclically advance the target triple. -/
@[expose]
def advance (h : Fin 3) (x : Nine.Triple) : Nine.Triple :=
  if h = 0 then x else if h = 1 then Nine.shift x else Nine.shift (Nine.shift x)

/-- One directed rectangle. -/
@[expose]
def entry (p : Digits.Triple) (r : Row) (h : Fin 3) (d i : Fin 7) : Nine.Triple :=
  Nine.column (select p r i) (advance h (select p r (i-d)))

/-- Mass in the complete column. -/
@[expose]
def tally (p : Digits.Triple) (r : Row) (h : Fin 3) (d : Fin 7) : ℕ :=
  total (fun i => (entry p r h d i).1)

/-- Sum of the squares in one triple. -/
@[expose]
def square (x : Nine.Triple) : ℕ := x.1*x.1 + x.2.1*x.2.1 + x.2.2*x.2.2

/-- Sum of squares of all twelve populations. -/
@[expose]
def energy (r : Row) : ℕ :=
  square r.1 + square r.2.1 + square r.2.2.1 + square r.2.2.2

variable {A B : Grid} {D E : Strip} {p q : Digits.Triple}

private theorem advance_eq (D : Strip) (j : Fin 7) (h : Fin 3) :
    advance h (triple D j 1) = triple D j (Multiplicative.ofAdd h) := by
  fin_cases h <;> rfl

theorem entry_read (a : Frame 9 (counts p 1) A D) (v : Valid p)
    (h : Fin 3) (d i : Fin 7) :
    entry p (read D p) h d i =
      Nine.column (triple D i 1) (triple D (i-d) (Multiplicative.ofAdd h)) := by
  rw [entry, select_read a v, select_read a v, advance_eq]

theorem tally_read (a : Frame 9 (counts p 1) A D) (v : Valid p) (h : Fin 3) (d : Fin 7) :
    tally p (read D p) h d = mass D (Multiplicative.ofAdd h) d := by
  simp only [tally, total_eq, entry_read a v, mass]
  refine sum_congr rfl fun i _ => ?_
  rw [Nine.three_sum]
  rfl

theorem energy_read (a : Frame 9 (counts p 1) A D) (v : Valid p) :
    energy (read D p) = mass D 1 0 := by
  let f (i : Fin 7) := ∑ y : Nine.Three, D y i * D (y * 1) (i - 0)
  have eq := terms a v f (fun _ z => by simp [f, z])
  change _ = ∑ i, f i
  rw [← eq]
  simp only [f, Nine.three_sum, energy, square, read, triple, sub_zero, mul_one]

end ConductorDescent.Interval.Third
