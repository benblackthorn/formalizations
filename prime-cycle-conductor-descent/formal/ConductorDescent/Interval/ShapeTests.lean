module

public import ConductorDescent.Interval.ShapeGenerator

/-!
# Finite tests for incidence bins

The raw rows are integer coefficients of one generator. Compare all
sixteen ordered pairs of slots, including loops and both directions.
A full edge uses two of the three unmarked slots.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

/-- All four slots of one row, starting with the mark. -/
@[expose]
def sites : List (Option (Fin 3)) := [none, some 0, some 1, some 2]

/-- Every incidence of a residue must be in a designated list. -/
@[expose]
def only (q : ℕ) (d : ℤ) (a : Fin 3 → ℤ) (keep : Ends → Bool) : Bool :=
  sites.all fun i => sites.all fun j =>
    (gap a i j % q != d % q) || keep (i, j)

/-- One full incidence in the first row, none in the second. -/
@[expose]
def single (q : ℕ) (a b : Fin 3 → ℤ) (i j : Fin 3) : Bool :=
  let d := a i - a j
  (d % q != 0) && only q d a (· == (some i, some j)) && only q d b (fun _ => false)

/-- Two consecutive full incidences in the first row, none in the second. -/
@[expose]
def chain (q : ℕ) (a b : Fin 3 → ℤ) (i j t : Fin 3) : Bool :=
  let d := a i - a j
  (d % q != 0) && ((a j - a t) % q == d % q) &&
    only q d a (fun e => (e == (some i, some j)) || (e == (some j, some t))) &&
    only q d b (fun _ => false)

/-- One full incidence from each row. -/
@[expose]
def double (q : ℕ) (a b : Fin 3 → ℤ) (i j u v : Fin 3) : Bool :=
  let d := a i - a j
  (d % q != 0) && ((b u - b v) % q == d % q) &&
    only q d a (· == (some i, some j)) && only q d b (· == (some u, some v))

/-- Coefficients giving all entries of one row. -/
@[expose]
def Represents {k : ℕ} (x : Label k) (a : Fin 3 → ℤ) (A : Fin 3 → Label k) : Prop :=
  ∀ i, A i = a i • x

variable {k q : ℕ} {x : Label k} {a : Fin 3 → ℤ} {A : Fin 3 → Label k}

theorem Represents.at_gap (h : Represents x a A) (i j : Option (Fin 3)) :
    gap A i j = gap a i j • x := by
  cases i <;> cases j <;> simp [gap, h _, sub_smul]

theorem Represents.check (h : Represents x a A) (ord : addOrderOf x = q)
    {d : ℤ} {keep : Ends → Bool} (test : only q d a keep)
    (i j : Option (Fin 3)) (eq : gap A i j = d • x) : keep (i, j) := by
  have all (i : Option (Fin 3)) : i ∈ sites := by
    rcases i with _ | i
    · simp [sites]
    simp [sites]
    omega
  have hit := List.all_eq_true.mp (List.all_eq_true.mp test _ (all i)) _ (all j)
  rw [h.at_gap, residue ord] at eq
  simpa [eq] using hit

end ConductorDescent.Interval.Shape
