module

public import Mathlib.Data.Fintype.BigOperators

/-!
# Four fibres with seventh-root labels

The population of a row is a singleton and three blocks of five.
In a bisection it suffices to keep one order for the halves.
-/

public section

namespace ConductorDescent.Interval.Dyadic

/-- Population of each of the seven labels in a set of sites. -/
structure Row where
  /-- Number of sites with seventh-root label 0. -/
  a : ℕ
  /-- Number of sites with seventh-root label 1. -/
  b : ℕ
  /-- Number of sites with seventh-root label 2. -/
  c : ℕ
  /-- Number of sites with seventh-root label 3. -/
  d : ℕ
  /-- Number of sites with seventh-root label 4. -/
  e : ℕ
  /-- Number of sites with seventh-root label 5. -/
  f : ℕ
  /-- Number of sites with seventh-root label 6. -/
  g : ℕ

/-- Two groups of fibres of the same size. -/
abbrev Pair := Row × Row

/-- Four fibres, grouped according to the quotient of order two. -/
abbrev Quad := Pair × Pair

namespace Row

/-- All the sites together. -/
@[expose]
def plus (x y : Row) : Row :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g⟩

/-- Remaining label counts. -/
@[expose]
def rest (x y : Row) : Row :=
  ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d,x.e-y.e,x.f-y.f,x.g-y.g⟩

/-- Weight used to choose one of the two orders of a split. -/
@[expose]
def rank (x : Row) : ℕ :=
  x.a+17*(x.b+17*(x.c+17*(x.d+17*(x.e+17*(x.f+17*x.g)))))

/-- The five sites of a block with one common label. -/
@[expose]
def block (i : ℕ) : Row :=
  ⟨if i = 0 then 5 else 0,if i = 1 then 5 else 0,if i = 2 then 5 else 0,
    if i = 3 then 5 else 0,if i = 4 then 5 else 0,if i = 5 then 5 else 0,
    if i = 6 then 5 else 0⟩

/-- All sixteen sites, with the singleton labelled zero. -/
@[expose]
def inventory (i j k : ℕ) : Row :=
  (((Row.mk 1 0 0 0 0 0 0).plus (block i)).plus (block j)).plus (block k)

/-- Possible divisions into two sets of size n, up to exchanging them. -/
@[expose]
def split (x : Row) (n : ℕ) : List Pair :=
  (List.range (x.a+1)).flatMap fun a =>
  (List.range (x.b+1)).flatMap fun b =>
  (List.range (x.c+1)).flatMap fun c =>
  (List.range (x.d+1)).flatMap fun d =>
  (List.range (x.e+1)).flatMap fun e =>
  (List.range (x.f+1)).flatMap fun f =>
    let s := a+b+c+d+e+f
    let r := Row.mk a b c d e f (n-s)
    let t := x.rest r
    if s ≤ n ∧ n-s ≤ x.g ∧ r.rank ≤ t.rank then [(r,t)] else []

/-- Cyclic shift through one step. -/
@[expose]
def turn (x : Row) : Row := ⟨x.b,x.c,x.d,x.e,x.f,x.g,x.a⟩

/-- All possible pairs at equal labels. -/
@[expose]
def dot (x y : Row) : ℕ :=
  x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d+x.e*y.e+x.f*y.f+x.g*y.g

/-- The number of equal labels that could be paired by one bijection. -/
@[expose]
def meet (x y : Row) : ℕ :=
  min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d +
    min x.e y.e + min x.f y.f + min x.g y.g

end Row

/-- Statistics for differences one, two and three. -/
structure Score where
  /-- Pair count or capacity for label difference 1 modulo 7. -/
  a : ℕ
  /-- Pair count or capacity for label difference 2 modulo 7. -/
  b : ℕ
  /-- Pair count or capacity for label difference 3 modulo 7. -/
  c : ℕ

namespace Score

/-- Combine disjoint parts. -/
@[expose]
def plus (x y : Score) : Score := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩

/-- The congruence test for three differences. -/
@[expose]
def fits (x y : Score) (k : ℕ) : Bool :=
  (x.a + y.a) % 5 == k && (x.b + y.b) % 5 == k && (x.c + y.c) % 5 == k

/-- A total above six needs a lag with at least seven occurrences. -/
@[expose]
def room (x y : Score) : Bool :=
  (x.a ≤ 6 || 7 ≤ y.a) && (x.b ≤ 6 || 7 ≤ y.b) && (x.c ≤ 6 || 7 ≤ y.c)

end Score

/-- Counts of ordered pairs from the first to the second set. -/
@[expose]
def pairs (x y : Row) : Score :=
  ⟨x.turn.dot y,x.turn.turn.dot y,x.turn.turn.turn.dot y⟩

/-- Upper bounds at a lag preserving a set of sites. -/
@[expose]
def capacity (x : Row) : Score :=
  ⟨x.turn.meet x,x.turn.turn.meet x,x.turn.turn.turn.meet x⟩

/-- Pairs whose endpoints lie in the same part of a bisection. -/
@[expose]
def within (x : Pair) : Score := (pairs x.1 x.1).plus (pairs x.2 x.2)

/-- Pairs within a single one of the four fibres. -/
@[expose]
def internal (x : Quad) : Score := (within x.1).plus (within x.2)

/-- Upper bounds at a lag preserving every fibre. -/
@[expose]
def limit (x : Quad) : Score :=
  ((capacity x.1.1).plus (capacity x.1.2)).plus
    ((capacity x.2.1).plus (capacity x.2.2))

/-- A lag exchanging the halves either acts as two transpositions
or as a four-cycle. The second bit exchanges the last two fibres. -/
@[expose]
def across (x : Quad) (cyclic flip : Bool) : Score :=
  let (a,b) := x.1
  let (c,d) := if flip then x.2.swap else x.2
  let (p,q) := if cyclic then (b,a) else (a,b)
  ((pairs a c).plus (pairs b d)).plus ((pairs c p).plus (pairs d q))

end ConductorDescent.Interval.Dyadic
