module

public import ConductorDescent.Interval.DyadicRows

/-!
# Successive bisections at sixteen

First use the quotient of order two, then the kernel of the quotient
of order four, and finally one lag interchanging the halves.
-/

public section

namespace ConductorDescent.Interval.Dyadic

/-- A half and a quarter of the group give seven and three
nonidentity lags, respectively. The other two fibres give four each. -/
@[expose]
def impossible (x y : Quad) : Bool :=
  !(internal x).fits (internal y) 1 ||
    !((internal x).plus (internal y)).room ((limit x).plus (limit y)) ||
    [false,true].all fun p => [false,true].all fun u => [false,true].all fun v =>
      !(across x p u).fits (across y p v) 3

/-- Split each part of the bisection into two fibres of four sites. -/
@[expose]
def refineRow (x : Pair) : List Quad :=
  (x.1.split 4).flatMap fun a => (x.2.split 4).map fun b => (a,b)

/-- Test all refinements if the two rows’ within-half counts sum to four
modulo five at each of the three differences. -/
@[expose]
def reject (x y : Pair) : Bool :=
  !(within x).fits (within y) 4 ||
    (refineRow x).all fun a => (refineRow y).all fun b => impossible a b

/-- Bisections for a fixed nondecreasing triple. -/
@[expose]
def halves (i j k : ℕ) : List Pair := (Row.inventory i j k).split 8

/-- Multiplying all labels by one common unit leaves sixteen possibilities
for the first triple, listed in nondecreasing order. -/
@[expose]
def firsts : List (ℕ × ℕ × ℕ) :=
  [(0,0,0),(0,0,1),(0,1,1),(0,1,2),(0,1,3),(0,1,6),(1,1,1),(1,1,2),
    (1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6)]

/-- Group the two largest labels on the second row to bound the
number of bisections in each kernel calculation. -/
@[expose]
def bands : List (List (ℕ × ℕ)) :=
  [[(0,0),(0,1),(1,1),(0,2),(1,2),(2,2),(0,3),(1,3),(2,3),(3,3)],
   [(0,4),(1,4),(2,4),(3,4),(4,4)],
   [(0,5),(1,5),(2,5),(3,5)],[(4,5),(5,5)],
   [(0,6),(1,6),(2,6),(3,6)],[(4,6)],[(5,6),(6,6)]]

/-- Bisections on the other row. -/
@[expose]
def others (band : List (ℕ × ℕ)) : List Pair :=
  band.flatMap fun jk => (List.range (jk.1+1)).flatMap fun i => halves i jk.1 jk.2

/-- Check one triple on the first row against one band on the second. -/
@[expose]
def checked (p : ℕ × ℕ × ℕ) (band : List (ℕ × ℕ)) : Bool :=
  (halves p.1 p.2.1 p.2.2).all fun x => (others band).all fun y => reject x y

/-- Every band has been tested. -/
@[expose]
def Done (p : ℕ × ℕ × ℕ) : Prop := ∀ b ∈ bands, checked p b = true

end ConductorDescent.Interval.Dyadic
