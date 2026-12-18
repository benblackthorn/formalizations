module

public import ConductorDescent.Applications.DifferenceTests

/-!
# A local obstruction in a directed difference table

At a difference d with one representation in this table, the
other table would have at least four. Their cross differences
need at least seven positions about d. Only positions of
intermediate multiplicity in this table are available, apart
from at most one exceptional position.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

/-- Number of sites selected by a test among the first n positions. -/
@[expose]
def weight (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => weight f n + if f n then 1 else 0

/-- A contribution from one specified upper site. -/
@[expose]
def hit (M i d : ℕ) : ℕ :=
  if M.testBit ((i + 29 - d) % 29) then 1 else 0

/-- The representation count with upper sites 0, 1, z, x, y. -/
@[expose]
def entries (z x y M d : ℕ) : ℕ :=
  hit M 0 d + hit M 1 d + hit M z d + hit M x d + hit M y d

/-- A multiplicity other than zero or five. -/
@[expose]
def partialAt (f : ℕ → ℕ) (i : ℕ) : Bool := f i != 0 && f i != 5

/-- Sites of intermediate multiplicity whose reflection has the same property. -/
@[expose]
def both (f : ℕ → ℕ) (d i : ℕ) : Bool :=
  partialAt f i && partialAt f ((2 * d + 29 - i) % 29)

/-- Reject if some singleton has too little room for the opposite table. -/
@[expose]
def rejects (z x y n M : ℕ) : Bool :=
  let f := entries z x y M
  let e := if weight (fun i => f i != 0) 29 < n + 5 then 2 else 0
  !below (fun d => f d != 1 || decide (7 ≤ weight (both f d) 29 + e)) 29

/-- Check every n-site subset of a set of size at most n+1. -/
@[expose]
def large (z x y n R : ℕ) : Bool :=
  let k := weight R.testBit 29
  if k == n then rejects z x y n R
  else k == n + 1 && below (fun i => !R.testBit i || rejects z x y n (R ^^^ 2 ^ i)) 29

end ConductorDescent.ThinProducts
