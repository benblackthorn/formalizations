module

public import ConductorDescent.Interval.SevenSites.Lifts

/-!
# Removing a common component from the heights

If the pivot t is nonzero modulo five, use its residue as the unit.
On the three allowed residues the centered lift respects subtraction,
including the differences 2 and −2.
-/

public section

namespace ConductorDescent.Interval.SevenSites

/-- For nonzero r, the integer from −2 to 2 whose multiple of r is s modulo five. -/
@[expose] def center (r s : Digit) : ℤ :=
  if s = 0 then 0 else if s = r then 1 else if s = -r then -1 else if s = r+r then 2 else -2

theorem center_at : ∀ r : Digit, r ≠ 0 → center r r = 1 ∧ center r (-r) = -1 := by
  decide +kernel

theorem center_zero (r : Digit) : center r 0 = 0 := by simp [center]

private theorem difference : ∀ r s u : Digit, r ≠ 0 → Near r s → Near r u →
    center r (s-u) = center r s - center r u := by
  decide +kernel

/-- Residual height after removing the centered multiple of the pivot t. -/
@[expose] def rest (t x : ℤ) : ℤ := x - t * center (residue t) (residue x)

theorem rest_zero (t : ℤ) : rest t 0 = 0 := by
  simp [rest,residue,center_zero]

theorem rest_pivot {t : ℤ} (hn : residue t ≠ 0) : rest t t = 0 := by
  rw [rest, (center_at _ hn).1, mul_one, sub_self]

variable {a b : Line.Triple} {t x y : ℤ}

theorem rest_sub (h : Restricted a b) (ht : Used a b t) (hn : residue t ≠ 0)
    (hx : Used a b x) (hy : Used a b y) : rest t (x-y) = rest t x - rest t y := by
  have loc {z : ℤ} (hz : Used a b z) := near_value (reduce_pair h) (by simp [residue]) ht hn hz
  have sub : residue (x-y) = residue x - residue y := Int.cast_sub _ _
  unfold rest
  rw [sub, difference _ _ _ hn (loc hx) (loc hy)]
  ring

/-- Change the digit at x by a multiple of its residual quotient. -/
@[expose] def change (t d : ℤ) (k : Digit) (x : ℤ) : Digit :=
  residue x + k * residue (rest t x / d)

theorem change_zero (t d : ℤ) (k : Digit) : change t d k 0 = 0 := by
  simp [change,rest_zero,residue]

theorem change_pivot (d : ℤ) (k : Digit) (hn : residue t ≠ 0) :
    change t d k t = residue t := by
  rw [change, rest_pivot hn]
  simp [residue]

theorem change_sub (h : Restricted a b) (ht : Used a b t) (hn : residue t ≠ 0)
    {d : ℤ} (hd : d ≠ 0) (dv : ∀ z, Used a b z → d ∣ rest t z) (k : Digit)
    (hx : Used a b x) (hy : Used a b y) :
    change t d k (x-y) = change t d k x - change t d k y := by
  have eq : rest t (x-y) / d = rest t x / d - rest t y / d := by
    apply mul_left_cancel₀ hd
    have dm : d ∣ rest t (x-y) := (rest_sub h ht hn hx hy).symm ▸
      dvd_sub (dv _ hx) (dv _ hy)
    rw [Int.mul_ediv_cancel' dm, mul_sub, Int.mul_ediv_cancel' (dv _ hx),
        Int.mul_ediv_cancel' (dv _ hy), rest_sub h ht hn hx hy]
  simp only [change, eq, residue, Int.cast_sub]
  ring

end ConductorDescent.Interval.SevenSites
