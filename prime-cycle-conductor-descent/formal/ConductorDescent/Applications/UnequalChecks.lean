module

public import ConductorDescent.Applications.ColumnBank
public import ConductorDescent.Applications.UnequalProposal
public import ConductorDescent.Applications.UnequalTrials

/-!
# Checking the proposed signed masks

Check the five-set anchor, the two disjoint supports and
their cardinalities. The ordering uses the two sizes and
the symmetry of the anchor before membership.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

/-- One column of the proposed triples. -/
@[expose]
def field (i : ℕ) : ℕ := ColumnBank.column pieces i &&& DigitCheck.mask 124000

/-- Sites with positive sign. -/
@[expose]
def up (i : ℕ) : ℕ := field i

/-- Sites with negative sign. -/
@[expose]
def down (i : ℕ) : ℕ := field (29 + i)

/-- The five sites at label one. -/
@[expose]
def anchor (i : ℕ) : ℕ := field (58 + i)

/-- Mark a failure of disjointness. -/
@[expose]
def overlaps : ℕ :=
  Plane.anyBit (fun i => (anchor i &&& (up i ||| down i)) ||| (up i &&& down i)) 29

/-- The anchor is invariant under reflection about zero. -/
@[expose]
def fixed : ℕ :=
  DigitCheck.mask 124000 ^^^ Plane.anyBit (fun i => anchor i ^^^ anchor ((28 * i) % 29)) 29

/-- Check the sizes of the two supports. -/
@[expose]
def allowed : ℕ :=
  sizes (OddCatalog.walk 30 up (fun _ => 1) 29) (OddCatalog.walk 30 down (fun _ => 1) 29)

/-- The reversed orientation at equal support sizes. -/
@[expose]
def inverted : ℕ :=
  let same := Plane.anyBit (fun j =>
    OddCatalog.walk 30 up (fun _ => 1) 29 j &&& OddCatalog.walk 30 down (fun _ => 1) 29 j) 6
  OddCatalog.gt up down 29 &&& same

/-- Membership, orientation, symmetry and size bits in increasing order of significance. -/
@[expose]
def tag (j : ℕ) : ℕ :=
  if j < 87 then field j else if j = 87 then inverted else if j = 88 then fixed else
    if j < 95 then OddCatalog.walk 30 down (fun _ => 1) 29 (j - 89) &&& DigitCheck.mask 124000
    else OddCatalog.walk 30 up (fun _ => 1) 29 (j - 95) &&& DigitCheck.mask 124000

/-- The signed difference of the two support indicators. -/
@[expose]
def signs (i : ℕ) : Lanes := OddCatalog.small (fun j => ⟨up j ||| down j, 0, down j⟩) i

/-- Directed product of the anchor and the difference. -/
@[expose]
def product (t : ℕ) : Lanes :=
  total (fun i => times (mark (anchor i)) (signs ((i + t) % 29))) 29

/-- A nonzero skew in at least one direction. -/
@[expose]
def skewed : ℕ :=
  Plane.anyBit (fun i => (diff (product (i + 1)) (product (29 - (i + 1)))).nz) 14

theorem admissible : OddCatalog.walk 30 anchor (fun _ => 1) 29 5 = DigitCheck.mask 124000 ∧
    allowed = DigitCheck.mask 124000 ∧ overlaps = 0 ∧
    OddCatalog.walk 29 anchor id 29 0 &&& DigitCheck.mask 124000 = DigitCheck.mask 124000 ∧
    Triples.smaller anchor = 0 := by decide +kernel

theorem sorted : OddCatalog.gt (fun j => tag j >>> 1) tag 111 = DigitCheck.mask 123999 := by
  decide +kernel

theorem balanced : skewed = 0 := by decide +kernel

end ConductorDescent.Unequal
