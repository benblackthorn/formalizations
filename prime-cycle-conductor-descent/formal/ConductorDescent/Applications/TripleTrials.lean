module

public import ConductorDescent.Applications.TripleProposal
public import ConductorDescent.Applications.RefinementRecovery
public import ConductorDescent.Applications.OddPop

/-!
# Trials for ternary masks

The smallest part has size four, five or nine. Fix this part
and model the other two by signs, setting the fixed part to
zero. The first twenty-nine equations impose these zeroes and
the last fourteen compare each lag with its negative.
-/

public section

namespace ConductorDescent.Triples

open DigitCheck

/-- Column j of the proposed list of smallest parts. -/
@[expose]
def seedColumn (j : ℕ) : ℕ := OddCatalog.small
  (fun i => proposedColumn proposal.1 i &&& DigitCheck.mask 12554) j

/-- A window of w consecutive candidates starting at a. -/
@[expose]
def chunk (a w i : ℕ) : ℕ :=
  OddCatalog.small (fun j => (seedColumn j >>> a) &&& DigitCheck.mask w) i

/-- Diagonal equations followed by one skew equation per independent lag. -/
@[expose]
def equations (a w l : ℕ) : Lanes :=
  let S := chunk a w
  if l < 29 then mark (S l <<< (w * l)) else
    let t := l - 29 + 1
    collect w (fun i => diff (mark (S ((i + t) % 29))) (mark (S ((29 + i - t) % 29)))) 29

/-- Reconstruct every sign vector determined by its free coordinates. -/
@[expose]
def vector (a w d i : ℕ) : Lanes :=
  OddCatalog.small (fun l =>
    let r := basis w 29 43 d (equations a w) l
    total (fun j => times (broadcast w (2 ^ d) (get w j r))
      (Refinement.signs w d j)) d) i

/-- The second part consists of the negative entries. -/
@[expose]
def second (a w d i : ℕ) : ℕ :=
  (vector a w d i).neg &&& (vector a w d i).nz

/-- Allow the sizes of the second part consistent with the first. -/
@[expose]
def sizes (k : ℕ) (size : ℕ → ℕ) : ℕ :=
  if k = 9 then size 10 else if k = 5 then
    size 5 ||| size 9 ||| size 10 ||| size 14 ||| size 15 ||| size 19
  else size 5 ||| size 10 ||| size 15 ||| size 20

/-- Flag assignments with a negative sign beyond the last free coordinate. -/
@[expose]
def excess (w d : ℕ) (P : ℕ → Lanes) : ℕ :=
  Plane.anyBit (fun j =>
    repeatBits w (2 ^ d) (Plane.anyBit (tally w P 29) (j + 1)) &&&
      (Refinement.signs w d j).neg) d

/-- Incorrect support or magnitude. -/
@[expose]
def bad (a w d : ℕ) : ℕ :=
  let x := vector a w d
  let q := DigitCheck.mask (w * 2 ^ d)
  Plane.anyBit (fun i =>
    ((x i).nz ^^^ q ^^^ repeatBits w (2 ^ d) (chunk a w i)) ||| ((x i).two &&& (x i).nz)) 29

/-- All candidates passing the necessary tests. -/
@[expose]
def kept (a w d k : ℕ) : ℕ :=
  let q := DigitCheck.mask (w * 2 ^ d)
  let skip := excess w d (pivot w 29 43 (equations a w)) ||| bad a w d
  q &&& (q ^^^ skip) &&& sizes k (OddCatalog.walk 30 (second a w d) (fun _ => 1) 29)

/-- A fixed site must have a pivot. -/
@[expose]
def missing (a w : ℕ) : ℕ :=
  let P := pivot w 29 43 (equations a w)
  Plane.anyBit (fun i => chunk a w i &&& (DigitCheck.mask w ^^^ hit w P i)) 29

/-- Checks on the input window and its echelon form. -/
@[expose]
def passes (a w d k : ℕ) : Bool :=
  let P := pivot w 29 43 (equations a w)
  let q := DigitCheck.mask w
  w * 2 ^ d ≤ OddCatalog.width && k < 30 &&
    (OddCatalog.walk 30 (chunk a w) (fun _ => 1) 29 k &&& q == q) &&
    (Plane.anyBit (tally w P 29) (d + 1) == q) && missing a w == 0

/-- Failed preliminary checks force a count larger than the entire target. -/
@[expose]
def bound (a w d k : ℕ) : ℕ :=
  if passes a w d k then OddCatalog.pop (kept a w d k) else 42641

/-- Total of successive full windows of size 512 for masks of size nine. -/
@[expose]
def series (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => series a n + bound (a + 512 * n) 512 8 9

end ConductorDescent.Triples
