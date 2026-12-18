module

public import ConductorDescent.Applications.ArcCorr

/-!
# Reading the signed tone modulo sixteen

Add the two linear counts to twice the correlation. At zero
the correction of minus twelve contributes four to the low
places. All later comparisons need only these four places.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- Tone before the correction at zero. -/
@[expose]
def baseTone (x : Bits) (d : ℕ) :=
  let u := low 3 (site x 0 d)
  let v := low 3 (site x 0 ((25-d)%25))
  add (Binary.shift 1 (line x d)) (add u v 0) 0

/-- Correct the zero entry in four places. -/
@[expose]
def tune (x : Bits) (d : ℕ) :=
  if d = 0 then add (baseTone x 0) (fill 4) 0 else baseTone x d

private theorem sum_low (x y : Bits) (i : ℕ) :
    value (add x y 0) 4 i = (value x 4 i + value y 4 i) % 16 := by
  have he := read_add x y 0 4 i
  rw [show digit ((0 : ℕ).testBit i) = 0 by simp [digit], Nat.add_zero] at he
  generalize digit _ = k at he
  have hv := read_lt (add x y 0) 4 i
  omega

private theorem double_low (x : Bits) (i : ℕ) :
    value (Binary.shift 1 x) 4 i = 2*(value x 11 i % 8) := by
  rw [show 4 = 1+3 from rfl, read_shift]
  have hh : slice x 0 = x := by funext j; simp [slice]
  have he := read_slice (m := 11) (n := 3) (a := 0) (i := i) x (by decide)
  rw [hh, piece, Nat.shiftRight_zero] at he
  rw [he]
  rfl

variable {i : ℕ}

theorem read_tune (hi : i < width) (x : Bits) (d : Digit 5) :
    value (tune x d.val) 4 i = residue (tone (row x i) d) := by
  have hd : (-d).val = (25-d.val)%25 :=
    (by decide +kernel : ∀ u : Digit 5, (-u).val = (25-u.val)%25) d
  have he : value (baseTone x d.val) 4 i =
      (2*(value (line x d.val) 11 i % 8) + (row x i 0 d + row x i 0 (-d))%16)%16 := by
    rw [baseTone, ← hd, sum_low, sum_low, read_low _ (by decide), read_low _ (by decide),
      double_low, ← site_val x i 0 d, ← site_val x i 0 (-d)]
    rfl
  rw [tone, ← read_line hi, residue, tune]
  by_cases h : d = 0
  · subst d
    rw [ite_eq_left (by decide), sum_low, read_fill hi (by decide)]
    rw [show (0 : Digit 5).val = 0 from rfl] at he
    rw [he, show mark (0 : Digit 5) = 1 by simp [mark]]
    change _ = ((2*(value (line x 0) 11 i : ℤ) + _ + _ - _) % 16).toNat
    omega
  rw [ite_eq_right (show d.val ≠ 0 by simp [h]), he, show mark d = 0 by simp [mark,h]]
  omega

end ConductorDescent.Pentagon.Parity
