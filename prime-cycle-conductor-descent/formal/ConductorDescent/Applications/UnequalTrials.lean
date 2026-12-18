module

public import ConductorDescent.Applications.TwinTrials
public import ConductorDescent.Applications.TripleLinear

/-!
# Enumerating signed differences on an anchor

Use the skew equations on the complement of a five-set
and impose one additional mass equation. Every free site
has value minus one, zero or one.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

/-- The skew system with an additional equation of total mass zero. -/
@[expose]
def matrix (a w i : ℕ) : Lanes :=
  if i < 43 then Triples.equations a w i else mark (DigitCheck.mask (w * 29))

/-- Ternary coordinates shifted to the centred representatives. -/
@[expose]
def ternary (w d i : ℕ) : Lanes :=
  diff (Twin.trit w d i) (mark (DigitCheck.mask (w * 3 ^ d)))

/-- All candidate signed masks on this interval. -/
@[expose]
def words (a w d i : ℕ) : Lanes := OddCatalog.small (fun l =>
  let y := basis w 29 44 d (matrix a w) l
  total (fun j => times (broadcast w (3 ^ d) (get w j y)) (ternary w d j)) d) i

/-- Sites with negative value, in the indicated slice. -/
@[expose]
def neg (x : ℕ → Lanes) (b i : ℕ) : ℕ := ((x i).nz &&& (x i).neg) >>> b

/-- Sites with positive value, in the indicated slice. -/
@[expose]
def pos (x : ℕ → Lanes) (b i : ℕ) : ℕ := ((x i).nz >>> b) ^^^ neg x b i

/-- The allowed pairs of support sizes. -/
@[expose]
def sizes (p q : ℕ → ℕ) : ℕ :=
  Plane.anyBit (fun j => q j &&& ((if j = 0 then 0 else p j) ||| p (j + 5) ||| p (j + 10))) 6

/-- Slice of the cases that reconstruct signed masks of admissible sizes. -/
@[expose]
def keep (a w d b : ℕ) : ℕ :=
  let x := words a w d
  let bad := Plane.anyBit (fun i => (x i).nz &&& (x i).two) 29
  let good := (DigitCheck.mask (w * 3 ^ d) >>> b) &&& (OddCatalog.space ^^^ (bad >>> b))
  good &&& sizes (OddCatalog.walk 30 (pos x b) (fun _ => 1) 29)
    (OddCatalog.walk 30 (neg x b) (fun _ => 1) 29)

/-- Width and free-coordinate checks at each anchor. -/
@[expose]
def valid (a w d : ℕ) : Bool :=
  decide (w * 3 ^ d ≤ 2 * OddCatalog.width) &&
    (tally w (pivot w 29 44 (matrix a w)) 29 d == DigitCheck.mask w)

/-- The upper count, with a second slice if needed. -/
@[expose]
def count (a w d : ℕ) : ℕ :=
  if valid a w d then
    OddCatalog.pop (keep a w d 0) +
      if w * 3 ^ d ≤ OddCatalog.width then 0 else OddCatalog.pop (keep a w d OddCatalog.width)
  else 124001

end ConductorDescent.Unequal
