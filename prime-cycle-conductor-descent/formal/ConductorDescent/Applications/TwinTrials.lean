module

public import ConductorDescent.Applications.TwinData
public import ConductorDescent.Applications.OddPop

/-!
# Weighted sums on the nineteen remaining sites

The unknown word takes values zero, one and two. Its
support misses the ten-set and its skew against that set
vanishes. Enumerate the trits at all free columns. Keep
only words with nonnegative representatives adding to nine.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

/-- Read a block of the proposed ten-sets. -/
@[expose]
def bundle (a w j : ℕ) : ℕ := OddCatalog.small
  (fun i => (start i >>> a) &&& DigitCheck.mask w) j

/-- Twenty-nine diagonal rows and fourteen skew rows. -/
@[expose]
def matrix (a w l : ℕ) : Lanes :=
  let S := bundle a w
  if l < 29 then mark (S l <<< (w * l)) else
    let t := l - 29 + 1
    collect w (fun i => diff (mark (S ((i + t) % 29))) (mark (S ((29 + i - t) % 29)))) 29

/-- The jth trit of every assignment on d free sites. -/
@[expose]
def trit (w : ℕ) : ℕ → ℕ → Lanes
  | 0, _ => blank
  | d + 1, j =>
    let k := w * 3 ^ d
    if j = d then collect k (fun i => uniform k i) 3
    else broadcast k 3 (trit w d j)

/-- All values at site i, by back substitution. -/
@[expose]
def values (a w d i : ℕ) : Lanes :=
  OddCatalog.small (fun l =>
    let r := basis w 29 43 d (matrix a w) l
    total (fun j => times (broadcast w (3 ^ d) (get w j r)) (trit w d j)) d) i

/-- The double sites contribute once to each of the two counts. -/
@[expose]
def twice (x : ℕ → Lanes) (i : ℕ) : ℕ := (x i).nz &&& (x i).two

/-- Indices of admissible trials. -/
@[expose]
def eligible (a w d : ℕ) : ℕ :=
  let x := values a w d
  let q := DigitCheck.mask (w * 3 ^ d)
  let neg := Plane.anyBit (fun i => (x i).nz &&& (x i).neg) 29
  let size := OddCatalog.walk 30 (fun i => (x i).nz) (fun _ => 1) 29
  let doubled := OddCatalog.walk 30 (twice x) (fun _ => 1) 29
  q &&& (q ^^^ neg) &&& Plane.anyBit (fun n => size (9 - n) &&& doubled n) 5

/-- The width and exact number of free coordinates are checked at each address. -/
@[expose]
def valid (a w d : ℕ) : Bool :=
  decide (w * 3 ^ d ≤ OddCatalog.width) &&
    (tally w (pivot w 29 43 (matrix a w)) 29 d == DigitCheck.mask w)

/-- An invalid block forces the bound above the total. -/
@[expose]
def ceiling (a w d : ℕ) : ℕ :=
  if valid a w d then OddCatalog.pop (eligible a w d) else 59804

end ConductorDescent.Twin
