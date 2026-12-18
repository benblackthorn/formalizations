module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.PlaneSieve

/-!
# Parallel arithmetic modulo five

Represent a residue-valued function by its five level sets.
Addition and multiplication use the addition and multiplication
tables of residues. The free choice on a doubled class is a residue
and a choice whether to negate it at the second location.
-/

public section

namespace ConductorDescent.Plane

open Packed renaming Bits → Values

/-- Constant zero. -/
@[expose]
def zeros : Values := fun i => if i = 0 then all else 0

/-- Lookup on the residue interval with literal arguments. -/
@[expose]
def lookup (f : Values) (i : ℕ) : ℕ :=
  if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else if i = 3 then f 3 else f 4

/-- Sum of two functions. -/
@[expose]
def add (X Y : Values) : Values :=
  fun i => anyBit (fun j => lookup X j &&& lookup Y ((i + 5 - j) % 5)) 5

/-- Product of two functions. -/
@[expose]
def mul (X Y : Values) : Values :=
  fun i => anyBit (fun j => anyBit (fun k =>
    if j * k % 5 = i then lookup X j &&& lookup Y k else 0) 5) 5

/-- Sum indexed by a list. -/
@[expose]
def total {α : Type} (f : α → Values) : List α → Values
  | [] => zeros
  | x :: l => add (f x) (total f l)

/-- Read the sign choice for one position in a signed class. -/
@[expose]
def signValue (t r i k : ℕ) : ℕ :=
  if number t r i = 0 then 0
  else if firstLoc (digit t (column i)) = place r i ∨ k < 5 then k % 5
  else (5 - k % 5) % 5

/-- Project the first residue or its possible negative. -/
@[expose]
def projected (first : Bool) (i : ℕ) : Values :=
  fun a => plane i (fun k => (if first || k < 5 then k % 5 else (5 - k % 5) % 5) == a)

/-- The four projections have the same masks across all supports. -/
@[expose]
def readColumn (b : Bool) (i : ℕ) : Values :=
  if i = 0 then projected b 0 else if i = 1 then projected b 1
  else if i = 2 then projected b 2 else projected b 3

/-- Imbalance at an ordinary position in the signed list. -/
@[expose]
def ordinary (t r i : ℕ) : Values :=
  if number t r i = 0 then zeros
  else if firstLoc (digit t (column i)) = place r i then readColumn true (column i)
  else readColumn false (column i)

/-- Occupied ordinary positions of one row. -/
@[expose]
def occupied (t r : ℕ) : List ℕ :=
  (List.range 9).filter fun i => i != 0 && number t r i != 0

/-- Use the negative row sum at the marked position. -/
@[expose]
def value (t r i : ℕ) : Values :=
  if i = 0 then fun a => total (ordinary t r) (occupied t r) ((5 - a) % 5)
  else ordinary t r i

/-- The contribution of one row at a difference, in parallel. -/
@[expose]
def products (t r : ℕ) (E : List (ℕ × ℕ)) : Values :=
  total (fun e => mul (value t r e.1) (value t r e.2))
    (E.filter fun e => number t r e.1 != 0 && number t r e.2 != 0)

/-- Require vanishing at each of the first n nonzero differences. -/
@[expose]
def correlations (x : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => all
  | d + 1 => let E := edges x (d + 1)
             correlations x t d &&& add (products t 0 E) (products t 1 E) 0

end ConductorDescent.Plane
