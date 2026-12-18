module

public import ConductorDescent.NineMotion.Unequal.Residual.Columns
public import ConductorDescent.NineMotion.Capacity.Rows

/-!
# Testing the smaller product

At a lag of multiplicity g in the large product, the smaller
product must supply at least the least nonnegative residue of
−g modulo five. Its support can extend beyond these positive
demands only at a center of reflection of their support.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog Pentagon.Binary Plane

/-- The rows with a given multiplicity in the larger product. -/
@[expose]
def atCount (t r : ℕ) :=
  exactly 1381 (cells (shortColumn 29) (shortColumn 0) t) 5 r

/-- The lag has positive demand. -/
@[expose]
def active (t : ℕ) :=
  small (fun j => outside 1381 (atCount j 0 ||| atCount j 5 ||| atCount j 10)) t

/-- The lag is active or a reflection center of the active support. -/
@[expose]
def allowed (t : ℕ) :=
  small (fun j => active j ||| outside 1381
    (anyBit (fun r => active r ^^^ active ((2*j+29-r)%29)) 29)) t

/-- Prefix of a column of responses, with the highest lag in the low block. -/
@[expose]
def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (f k &&& (2 ^ 1381 - 1)) ||| (pack f k <<< 1381)

/-- All allowed lags after a fixed displacement. -/
@[expose]
def shifted (d : ℕ) :=
  small (fun j => pack (fun t => allowed ((t+j)%29)) 29) d

/-- At site a the lag t is possible only if t+a−b is allowed
for every other site b of the same mask. -/
@[expose]
def compatible (a : ℕ) : List ℕ → ℕ
  | [] => 2 ^ 40049 - 1
  | b :: s => shifted ((a+29-b)%29) &&& compatible a s

/-- Tests on each of the five sites for all lags simultaneously. -/
@[expose]
def capacity (s : List ℕ) := s.map fun a => compatible a s

/-- For 1 ≤ r ≤ 4, test whether the larger count equals 5 − r or 10 − r. -/
@[expose]
def demand (r : ℕ) := pack (fun t => atCount t (5-r) ||| atCount t (10-r)) 29

/-- A demand between one and four exceeds the available capacity. -/
@[expose]
def deficit (s : List ℕ) :=
  let xs := capacity s
  let a := binary xs 0
  let b := binary xs 1
  let c := binary xs 2
  (demand 4 &&& outside 40049 c) |||
    (demand 3 &&& outside 40049 (c ||| (a &&& b))) |||
    (demand 2 &&& outside 40049 (c ||| b)) |||
    (demand 1 &&& outside 40049 (c ||| b ||| a))

/-- Collapse all lag blocks onto the same positions. -/
@[expose]
def collapse : ℕ → ℕ → ℕ
  | x, 0 => x
  | x, n+1 =>
    let y := (x &&& (2 ^ (2 ^ n * 1381) - 1)) ||| (x >>> (2 ^ n * 1381))
    collapse y n

/-- The positions which have no deficit at any lag. -/
@[expose]
def feasible (s : List ℕ) := outside 1381 (collapse (deficit s) 5)

/-- Check all dilations of the specified seeds. -/
@[expose]
def test (a n : ℕ) :=
  anyBit (fun j => anyBit (fun d => feasible (Capacity.sites (a+j) (d+1))) 28) n

end ConductorDescent.NineMotion.Unequal
