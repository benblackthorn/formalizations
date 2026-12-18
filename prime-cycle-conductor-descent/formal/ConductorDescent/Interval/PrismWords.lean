module

public import ConductorDescent.Interval.PrismValues

/-!
# A word of three-fibre populations

Read the seven colours in order. A partial word
need never exceed its prescribed population.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- All possible populations of a single colour with at most two sites. -/
@[expose]
def choices (n : ℕ) : List Nine.Triple :=
  if n = 0 then [(0,0,0)] else if n = 1 then [(1,0,0),(0,1,0),(0,0,1)]
  else [(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]

/-- Sum of a list of populations. -/
@[expose]
def total : List Nine.Triple → Nine.Triple
  | [] => (0,0,0)
  | x::xs =>
    let t := total xs
    (x.1+t.1,x.2.1+t.2.1,x.2.2+t.2.2)

/-- Generate words with prescribed multiplicities within the given totals. -/
@[expose]
def words : Nine.Triple → List ℕ → List (List Nine.Triple)
  | _,[] => [[]]
  | t,n::ns => (choices n).flatMap fun x =>
    if x.1 ≤ t.1 ∧ x.2.1 ≤ t.2.1 ∧ x.2.2 ≤ t.2.2 then
      (words (t.1-x.1,t.2.1-x.2.1,t.2.2-x.2.2) ns).map (x :: ·)
    else []

/-- The seven colours in their order of evaluation. -/
@[expose]
def colours : List (Fin 7) := [0,1,2,3,4,5,6]

/-- Combine the transforms of each letter at frequency j. -/
@[expose]
def evaluate (j : Fin 7) : List (Fin 7) → List Nine.Triple → R × R
  | c::cs,x::xs =>
    let z := evaluate j cs xs
    (chi j c * (coeff x).1 + z.1, chi (-j) c * (coeff x).2 + z.2)
  | _,_ => (0,0)

/-- The ordered word of a grade. -/
@[expose]
def line (A : Grid) (i : Fin 7) := colours.map (profile A i)

/-- The spectrum of the given word. -/
@[expose]
def transform (l : List Nine.Triple) : Spectrum := spectrum fun j => evaluate j colours l

theorem evaluate_eq (A : Grid) (i : Fin 7) :
    (fun j => evaluate j colours (line A i)) = entry A i := by
  funext j
  simp only [line, colours, List.map_cons, List.map_nil, evaluate, coeff_eq, entry,
    direct, reverse, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

theorem transform_eq (A : Grid) (i : Fin 7) :
    transform (line A i) = spectrum (entry A i) :=
  congrArg spectrum (evaluate_eq A i)

end ConductorDescent.Interval.Prism
