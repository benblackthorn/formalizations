module

public import ConductorDescent.Applications.ArcWindow
public import ConductorDescent.Applications.PentagonTotals

/-!
# Two columns of three-bit counts

Number the two time classes from zero, then the digits from zero
to twenty-four inside each class. Check that each class has
twelve occurrences.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- The field at one time and digit. -/
@[expose]
def site (x : Bits) (j d : ℕ) := slice x ((j*25+d)*3)

/-- The parity array read in one row of the bank. -/
@[expose]
def row (x : Bits) (i : ℕ) := read (value x 150 i)

/-- Both mass tests. -/
@[expose]
def sizes (x : Bits) :=
  requireAll (fun j => agrees (Check.totalColumns (site x j) 25) (fill 12) 12) 2

variable {x : Bits} {i j d : ℕ}

theorem site_count (x : Bits) (i : ℕ) (hj : j < 2) (hd : d < 25) :
    value (site x j d) 3 i = row x i j d := by
  rw [row, field _ hj hd, site, read_slice _ (by omega : (j*25+d)*3+3 ≤ 150)]
  rfl

theorem site_val (x : Bits) (i : ℕ) (j : ZMod 2) (d : Digit 5) :
    value (site x j.val d.val) 3 i = row x i j d := by
  rw [site_count _ _ (ZMod.val_lt j) (ZMod.val_lt d), ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

theorem sized (hi : i < width) (hs : (sizes x).testBit i = true) : Sized (row x i) := by
  intro j
  have hv := (require_bit hi _ _).mp hs j.val (ZMod.val_lt _)
  rw [agrees_bit hi, Check.read_total hi (by decide), read_fill hi (by decide), total_eq] at hv
  rw [cyclic_sum]
  refine Eq.trans ?_ hv
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [site_count _ _ (ZMod.val_lt j) (Finset.mem_range.mp hd), ZMod.natCast_zmod_val]

end ConductorDescent.Pentagon.Parity
