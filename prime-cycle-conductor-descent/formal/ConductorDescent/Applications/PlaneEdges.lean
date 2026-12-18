module

public import ConductorDescent.Applications.PlaneMasks

/-!
# Position choices for signed classes

Positions one to four are positive labels, positions five to
eight their negatives. Zero denotes the common marked slot.
Each digit chooses an unordered pair of locations. Locations
zero and one are the two orientations of the first row, and
two and three are those of the second.
-/

public section

namespace ConductorDescent.Plane

/-- First location in the ordered list of ten possibilities. -/
@[expose]
def firstLoc (k : ℕ) : ℕ := if k < 4 then 0 else if k < 7 then 1 else if k < 9 then 2 else 3

/-- Second location, allowing equality. -/
@[expose]
def lastLoc (k : ℕ) : ℕ := if k < 4 then k else if k < 7 then k - 3 else if k < 9 then k - 5
  else 3

/-- Multiplicity at one location within the class. -/
@[expose]
def multiplicity (k j : ℕ) : ℕ :=
  (if firstLoc k = j then 1 else 0) + if lastLoc k = j then 1 else 0

/-- Class number, counted from zero. -/
@[expose]
def column (i : ℕ) : ℕ := (i - 1) % 4

/-- Row zero or one, and orientation. -/
@[expose]
def place (r i : ℕ) : ℕ := 2 * r + if i ≤ 4 then 0 else 1

/-- Residue at a position of the signed list. -/
@[expose]
def residue (a b c i : ℕ) : ℕ :=
  let d := if i = 1 ∨ i = 5 then 1 else if i = 2 ∨ i = 6 then a
    else if i = 3 ∨ i = 7 then b else c
  if i = 0 then 0 else if i ≤ 4 then d else 25 - d

/-- Slot count in a given allocation. -/
@[expose]
def number (t r i : ℕ) : ℕ :=
  if i = 0 then 1 else multiplicity (digit t (column i)) (place r i)

/-- All allocations using the indicated label on that row. -/
@[expose]
def present (r i : ℕ) : ℕ :=
  if i = 0 then all else plane (column i) (fun k => 0 < multiplicity k (place r i))

/-- All allocations using the indicated label just once on that row. -/
@[expose]
def once (r i : ℕ) : ℕ :=
  if i = 0 then all else plane (column i) (fun k => multiplicity k (place r i) == 1)

/-- All allocations with at least one incidence at those two labels. -/
@[expose]
def together (i j : ℕ) : ℕ :=
  (present 0 i &&& present 0 j) ||| (present 1 i &&& present 1 j)

/-- All allocations with exactly one incidence at the specified ordered pair. -/
@[expose]
def unique (i j : ℕ) : ℕ :=
  omitBits (once 0 i &&& once 0 j) (present 1 i &&& present 1 j) |||
    omitBits (once 1 i &&& once 1 j) (present 0 i &&& present 0 j)

end ConductorDescent.Plane
