module

public import ConductorDescent.Applications.TripleSkew

/-!
# Proposed records for comparison

The first two masks determine the third by complementation.
A role in the range zero to two marks the middle part. A
dilation and a sign specify the proposed minimum comparison
key for this record.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- A partition marked with the index of its middle part. -/
abbrev Record := (Part × Part) × ℕ

/-- Number of rows in the proposed list. -/
@[expose]
def rows : ℕ := 127920

/-- One column of the proposed list of marked records. -/
@[expose]
def field (j : ℕ) : ℕ :=
  small (fun i => proposedColumn proposal.2 i &&& DigitCheck.mask rows) j

/-- Columns belonging to the first named part. -/
@[expose]
def left (j : ℕ) : ℕ := field j

/-- Columns belonging to the second named part. -/
@[expose]
def right (j : ℕ) : ℕ := small (fun i => field (29 + i)) j

/-- Read the two-bit role, with zero and one requiring the upper bit to be zero. -/
@[expose]
def role (i : ℕ) : ℕ :=
  if (field 59).testBit i then 2 else if (field 58).testBit i then 1 else 0

/-- Masks and the prescribed middle index at row i. -/
@[expose]
def item (i : ℕ) : Record := ((read left i, read right i), role i)

/-- Pick one of the three parts. -/
@[expose]
def part (S T : Part) (r : ℕ) : Part :=
  if r = 0 then S else if r = 1 then T else (S ∪ T)ᶜ

/-- Start at the marked middle and read the three parts cyclically. -/
@[expose]
def pick (X : Record) (n : ℕ) : Part := part X.1.1 X.1.2 ((X.2 + n) % 3)

/-- Columns for any one part of the partition. -/
@[expose]
def col (r j : ℕ) : ℕ :=
  if r = 0 then left j else if r = 1 then right j else flip (left j ||| right j)

/-- Columns at the indicated cyclic offset from the middle part. -/
@[expose]
def picked (n j : ℕ) : ℕ := small (fun h =>
  choose (field 59) (col ((2 + n) % 3) h)
    (choose (field 58) (col ((1 + n) % 3) h) (col (n % 3) h))) j

/-- The two recorded sizes must form a permissible ordered pair. -/
@[expose]
def legalSizes : ℕ :=
  let first := walk 30 left (fun _ => 1) 29
  let next := walk 30 right (fun _ => 1) 29
  (first 4 &&& sizes 4 next) ||| (first 5 &&& sizes 5 next) ||| (first 9 &&& sizes 9 next)

/-- Directed overlap at lag d has residue s. -/
@[expose]
def overlap (A B : ℕ → ℕ) (d s : ℕ) : ℕ :=
  small (fun t => small
    (walk 5 (fun i => A i &&& B ((i + t) % 29)) (fun _ => 1) 29) s) d

/-- Rows whose two opposite overlaps disagree at some lag. -/
@[expose]
def unbalanced : ℕ :=
  Plane.anyBit (fun d => Plane.anyBit (fun s =>
    overlap left right d s ^^^ overlap right left d s) 5) 29

/-- Check agreement with d on the first n bits of the four-bit dilation field, for n ≤ 4. -/
@[expose]
def agrees (d : ℕ) : ℕ → ℕ
  | 0 => space
  | n + 1 => agrees d n &&& (if d.testBit n then field (60 + n) else flip (field (60 + n)))

/-- The first component is the directed count out of the middle part.
The second is the directed count between the two extreme parts. -/
@[expose]
def component (fst : Bool) (d s : ℕ) : ℕ :=
  if fst then overlap (picked 0) (fun j => flip (picked 0 j)) d s
  else overlap (picked 1) (picked 2) d s

/-- A four-bit threshold at lag d, with either sign. -/
@[expose]
def threshold (fst rev : Bool) (d k : ℕ) : ℕ :=
  small (fun t => small (fun h =>
    if rev then Plane.anyBit (fun i => component fst t (1 + i)) (4 - h)
    else Plane.anyBit (fun i => component fst t (4 - i)) (4 - h)) k) d

/-- Negation also exchanges the two components. -/
@[expose]
def column (s : ℕ) (fst : Bool) (d k : ℕ) : ℕ :=
  choose s (threshold (!fst) true d k) (threshold fst false d k)

/-- Eight threshold bits per lag, starting at lag ten. -/
@[expose]
def keyColumn (d s n : ℕ) : ℕ :=
  column s (decide (4 ≤ n % 8)) ((d * (10 - n / 8)) % 29) (n % 4)

/-- Key at the proposed sign and dilation, in every row. -/
@[expose]
def best (n : ℕ) : ℕ :=
  Plane.anyBit (fun j => agrees (j + 1) 4 &&& keyColumn (j + 1) (field 64) n) 14

/-- Membership and role break ties between equal keys. -/
@[expose]
def fullColumn (n : ℕ) : ℕ := if n < 60 then field n else best (n - 60)

/-- Proposed values must be minimal under the same sign and strictly
smaller than all values with the opposite sign. -/
@[expose]
def violation (j : ℕ) : ℕ :=
  let s := field 64
  gt best (keyColumn (j + 1) s) 80 |||
    flip (gt (keyColumn (j + 1) (flip s)) best 80)

/-- A block of fourteen successive multipliers. -/
@[expose]
def violations (a : ℕ) : ℕ :=
  DigitCheck.mask rows &&& Plane.anyBit (fun j => violation (a + j)) 14

end ConductorDescent.Triples
