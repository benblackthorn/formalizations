module

public import ConductorDescent.Applications.TwinTrials
public import ConductorDescent.Applications.TripleColumns

/-!
# Ordering the ten-sets by the number of free sites

The proposed order groups equal dimensions. Each block
will have its dimension checked by elimination. The number
of possible canonical ten-sets is bounded by the earlier
complete list of odd-site masks.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

/-- Start of a new group in the proposed list. -/
@[expose]
def endIndex : ℕ → ℕ
  | 0 => 23712
  | 1 => 24574
  | 2 => 24595
  | _ => 24596

/-- The number of free variables indicated by the proposed group. -/
@[expose]
def group (i : ℕ) : ℕ :=
  if i < 23712 then 5 else if i < 24574 then 6 else if i < 24595 then 7
  else if i < 24596 then 8 else 10

/-- Group indicators above the site bits. -/
@[expose]
def label (j : ℕ) : ℕ := if j < 29 then start j else
  DigitCheck.mask 24739 ^^^ DigitCheck.mask (endIndex (j - 29))

/-- Members of the earlier affine roster having exactly ten sites. -/
@[expose]
def tens : ℕ := OddCatalog.walk 30 OddCatalog.entry (fun _ => 1) 29 10

theorem capacity : OddCatalog.pop tens = 24739 := by decide +kernel

theorem prepared : OddCatalog.walk 30 start (fun _ => 1) 29 10 = DigitCheck.mask 24739 ∧
    OddCatalog.walk 29 start id 29 0 &&& DigitCheck.mask 24739 = DigitCheck.mask 24739 ∧
    Triples.smaller start = 0 := by decide +kernel

theorem increasing :
    OddCatalog.gt (fun j => label j >>> 1) label 33 = DigitCheck.mask 24738 := by decide +kernel

end ConductorDescent.Twin
