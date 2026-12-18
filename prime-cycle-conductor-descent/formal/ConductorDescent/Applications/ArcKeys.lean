module

public import ConductorDescent.Applications.ArcRotate

/-!
# Both keys at all rotations

Realize subtraction by complementing the second entry and
providing a low carry. Reverse the subtraction for the second
sign. Pack the twelve residues and take the smaller key.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- One signed subtraction in the bank. -/
@[expose]
def gap (x : Bits) (a : ℕ) (b : Bool) (j : ℕ) :=
  let u := source x a (start j)
  let v := source x a (stop j)
  if b then add v (complement u) space else add u (complement v) space

/-- Concatenate the twelve differences. -/
@[expose]
def code (x : Bits) (a : ℕ) (b : Bool) := fields 4 (gap x a b)

/-- The smaller key at this rotation. -/
@[expose]
def leastCode (x : Bits) (a : ℕ) := canon (code x a false) (code x a true) 48

variable {i : ℕ}

private theorem sub (hi : i < width) {x y : Bits} {a b : ℤ}
    (hx : value x 4 i = residue a) (hy : value y 4 i = residue b) :
    value (add x (complement y) space) 4 i = residue (a-b) := by
  have he := read_add x (complement y) space 4 i
  rw [space_bit hi, show digit true = 1 from rfl] at he
  generalize digit _ = k at he
  have hm := read_complement hi y 4
  have hv := read_lt (add x (complement y) space) 4 i
  unfold residue at hx hy ⊢
  omega

theorem read_gap (hi : i < width) (x : Bits) (a : ℕ) (b : Bool) (j : ℕ) :
    value (gap x a b j) 4 i = residue
      (if b then -sample (spin a (row x i)) j else sample (spin a (row x i)) j) := by
  cases b
  · exact sub hi (read_source hi x a (start j)) (read_source hi x a (stop j))
  simp only [gap, ite_true, sample, neg_sub]
  exact sub hi (read_source hi x a (stop j)) (read_source hi x a (start j))

theorem read_code (hi : i < width) (x : Bits) (a : ℕ) (b : Bool) :
    value (code x a b) 48 i = key (spin a (row x i)) b := by
  rw [code, show 48 = 12*4 from rfl, read_fields (by decide), key]
  exact pack_congr fun j _ => read_gap hi x a b j

theorem read_least (hi : i < width) (x : Bits) (a : ℕ) :
    value (leastCode x a) 48 i = lower (spin a (row x i)) := by
  rw [leastCode, minimum hi, read_code hi, read_code hi, lower]

end ConductorDescent.Pentagon.Parity
