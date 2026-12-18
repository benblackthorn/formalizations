module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation

/-!
# Fifth-label counts on two halves

Record the labels on each side of a subgroup of order nine.
A lift of either quotient lag matches each half to a prescribed half.
-/

public section

namespace ConductorDescent.Interval.Pentad

/-- Counts or weights at the five residues. -/
structure Row where
  /-- Count or weight at residue 0 modulo five. -/
  a : ℕ
  /-- Count or weight at residue 1 modulo five. -/
  b : ℕ
  /-- Count or weight at residue 2 modulo five. -/
  c : ℕ
  /-- Count or weight at residue 3 modulo five. -/
  d : ℕ
  /-- Count or weight at residue 4 modulo five. -/
  e : ℕ

/-- The two populations on a single row. -/
abbrev Pair := Row × Row

namespace Row

/-- Read the slot at a given residue. -/
@[expose]
def get (x : Row) : Fin 5 → ℕ := ![x.a,x.b,x.c,x.d,x.e]

/-- Fill all five slots. -/
@[expose]
def ofFn (f : Fin 5 → ℕ) : Row := ⟨f 0,f 1,f 2,f 3,f 4⟩

/-- Componentwise addition. -/
@[expose]
def plus (x y : Row) : Row := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e⟩

/-- Shift the five coordinates cyclically one place to the left. -/
@[expose]
def turn (x : Row) : Row := ⟨x.b,x.c,x.d,x.e,x.a⟩

/-- Scalar product of weights with multiplicities. -/
@[expose]
def dot (x y : Row) : ℕ := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d+x.e*y.e

/-- Sum of the smaller multiplicities in each slot. -/
@[expose]
def meet (x y : Row) : ℕ :=
  min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d + min x.e y.e

/-- Take five correlations with a specified operation. -/
@[expose]
def all (x y : Row) (f : Row → Row → ℕ) : Row :=
  ⟨f x y,f x.turn y,f x.turn.turn y,f x.turn.turn.turn y,f x.turn.turn.turn.turn y⟩

/-- Compare two rows componentwise. -/
@[expose]
def below (x y : Row) : Bool :=
  x.a ≤ y.a && x.b ≤ y.b && x.c ≤ y.c && x.d ≤ y.d && x.e ≤ y.e

/-- True for rows invariant under inversion of the residue. -/
@[expose]
def symmetric (x : Row) : Bool := x.b == x.e && x.c == x.d

/-- Rank used only to keep one order of the halves. -/
@[expose]
def rank (x : Row) : ℕ := x.e+19*(x.d+19*(x.c+19*(x.b+19*x.a)))

/-- Enumerate bisections of the inventory. -/
@[expose]
def split (x : Row) : List Pair :=
  (List.range (x.a+1)).flatMap fun a =>
  (List.range (x.b+1)).flatMap fun b =>
  (List.range (x.c+1)).flatMap fun c =>
  (List.range (x.d+1)).flatMap fun d =>
    let s := a+b+c+d
    let r := Row.mk a b c d (9-s)
    let t := Row.mk (x.a-a) (x.b-b) (x.c-c) (x.d-d) (x.e-(9-s))
    if s ≤ 9 ∧ 9-s ≤ x.e ∧ r.rank ≤ t.rank then [(r,t)] else []

/-- The contribution of a seven-cycle to the fifth inventory. -/
@[expose]
def block (i : Fin 5) : Row :=
  ⟨if i = 0 then 7 else 0,if i = 1 then 7 else 0,if i = 2 then 7 else 0,
    if i = 3 then 7 else 0,if i = 4 then 7 else 0⟩

/-- A negative row has two seven-cycles and one punctured five-cycle
in the formal difference of inventories. -/
@[expose]
def negative (i j : Fin 5) : Row :=
  ((Row.mk 0 1 1 1 1).plus (block i)).plus (block j)

/-- A positive row has one seven-cycle, two five-cycles and the singleton. -/
@[expose]
def positive (i : Fin 5) : Row := (Row.mk 3 2 2 2 2).plus (block i)

end Row

/-- The fourteen possible vectors of pooled differences. -/
@[expose]
def options : List Row :=
  [⟨28,2,2,2,2⟩,⟨14,9,2,2,9⟩,⟨14,2,9,9,2⟩,
    ⟨7,16,2,9,2⟩,⟨7,9,16,2,2⟩,⟨7,2,9,2,16⟩,⟨7,2,2,16,9⟩,
    ⟨0,23,9,2,2⟩,⟨0,16,2,2,16⟩,⟨0,9,9,9,9⟩,⟨0,9,2,23,2⟩,
    ⟨0,2,23,2,9⟩,⟨0,2,16,16,2⟩,⟨0,2,2,9,23⟩]

/-- The inventory on the first row can be scaled by a common unit. -/
@[expose]
def firsts : List Row :=
  [⟨14,1,1,1,1⟩,⟨7,1,1,1,8⟩,⟨0,1,1,1,15⟩,⟨0,1,1,8,8⟩,⟨0,1,8,8,1⟩,
    ⟨10,2,2,2,2⟩,⟨3,2,2,2,9⟩]

/-- The full list of choices on the other row. -/
@[expose]
def others : List Row :=
  [⟨14,1,1,1,1⟩,⟨7,8,1,1,1⟩,⟨7,1,8,1,1⟩,⟨7,1,1,8,1⟩,⟨7,1,1,1,8⟩,
    ⟨0,15,1,1,1⟩,⟨0,1,15,1,1⟩,⟨0,1,1,15,1⟩,⟨0,1,1,1,15⟩,
    ⟨0,8,8,1,1⟩,⟨0,8,1,8,1⟩,⟨0,8,1,1,8⟩,⟨0,1,8,8,1⟩,⟨0,1,8,1,8⟩,⟨0,1,1,8,8⟩,
    ⟨10,2,2,2,2⟩,⟨3,9,2,2,2⟩,⟨3,2,9,2,2⟩,⟨3,2,2,9,2⟩,⟨3,2,2,2,9⟩]

/-- Accumulate a statistic on the two matched pairs of halves.
The flag is true for shifts outside the subgroup. -/
@[expose]
def matchHalves (x : Pair) (out : Bool) (f : Row → Row → Row) : Row :=
  let y := if out then x.swap else x
  (f x.1 y.1).plus (f x.2 y.2)

/-- Pooled sums of pair counts, omitting all diagonal pairs. -/
@[expose]
def total (x y : Pair) (out : Bool) : Row :=
  let f := fun u v : Row => u.all v Row.dot
  let z := (matchHalves x out f).plus (matchHalves y out f)
  if out then z else { z with a := z.a-36 }

/-- Componentwise upper bounds at a single lag. -/
@[expose]
def cap (x y : Pair) (out : Bool) : Row :=
  let f := fun u v : Row => u.all v Row.meet
  (matchHalves x out f).plus (matchHalves y out f)

end ConductorDescent.Interval.Pentad
