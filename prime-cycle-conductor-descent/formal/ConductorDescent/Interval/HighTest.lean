module

public import ConductorDescent.Interval.DyadicFold

/-!
# One row at a higher power

Use the same bisections and four fibres for both the fifth and
seventh projections. A positive total in any column at the three
kernel lags would require capacity at least five.
-/

public section

namespace ConductorDescent.Interval.High

open ConductorDescent.Interval.Dyadic

/-- Read the first five or seven entries of a population. -/
@[expose]
def atLabel (x : Row) : ℕ → ℕ
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d
  | 4 => x.e
  | 5 => x.f
  | _ => x.g

/-- Sum over the labels at the selected prime. -/
@[expose]
def addLabels (p : ℕ) (f : ℕ → ℕ) : ℕ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + if p = 5 then 0 else f 5 + f 6))))

/-- Count directed rectangles, using either areas or capacities. -/
@[expose]
def edges (p d : ℕ) (f : ℕ → ℕ → ℕ) (x : Row) : ℕ :=
  addLabels p (fun i => f (atLabel x i) (atLabel x ((i + p - d) % p)))

/-- Pool over two parts of a row. -/
@[expose]
def two (f : Row → ℕ) (x : Pair) : ℕ := f x.1 + f x.2

/-- Pool over all four fibres. -/
@[expose]
def four (f : Row → ℕ) (x : Quad) : ℕ := two f x.1 + two f x.2

/-- The tested columns. When p is five the last one repeats the
information at difference two. -/
@[expose]
def columns : List ℕ := [1,2,3]

/-- Congruence over the seven nonidentity lifts in the two halves. -/
@[expose]
def halfTest (p : ℕ) (x : Pair) : Bool :=
  columns.all fun d => two (edges p d (· * ·)) x % 5 == 0

/-- Total and capacity over the three nonidentity kernel lags. -/
@[expose]
def fibreTest (p : ℕ) (x : Quad) : Bool :=
  columns.all fun d =>
    let a := four (edges p d (· * ·)) x
    a % 5 == 0 && (a == 0 || 5 ≤ four (edges p d min) x)

/-- Test a single sorted triple of labels. -/
@[expose]
def check (p i j k : ℕ) : Bool :=
  (halves i j k).all fun x =>
    !halfTest p x || (refineRow x).all fun y => !fibreTest p y

/-- Check all sorted triples with positive largest entry k. -/
@[expose]
def band (p k : ℕ) : Bool :=
  (List.range (k+1)).all fun j => (List.range (j+1)).all fun i => check p i j k

end ConductorDescent.Interval.High
