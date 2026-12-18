module

public import ConductorDescent.Applications.CircleRead
public import ConductorDescent.Applications.ArcTone

/-!
# Circular product for the first column

For a reported code only its low twenty-five fields are
needed. Read the forward and reversed digit orders in the
wider fields and reduce the product once.
-/

public section

namespace ConductorDescent.Pentagon.Circle

open Grid Binary


/-- The first column written in wider fields. -/
@[expose]
def forward (x : ℕ) := pack 12 (cell x) 25

/-- The first column in reverse cyclic order. -/
@[expose]
def backward (x : ℕ) := pack 12 (fun j => cell x ((25-j)%25)) 25

/-- All twenty-five correlations at once. -/
@[expose]
def circular (x : ℕ) := (forward x * backward x) % modulus

theorem reflected (d : Digit 5) : (-d).val = (25-d.val)%25 :=
  (by decide +kernel : ∀ u : Digit 5, (-u).val = (25-u.val)%25) d

theorem initial (x : ℕ) (d : Digit 5) : Parity.read x 0 d = cell x d.val := by
  rw [Parity.read, show (0 : ZMod 2).val = 0 by decide, Nat.zero_mul, Nat.zero_add]

theorem first (x : ℕ) : forward x = encode (Parity.read x 0) := by
  apply pack_congr
  intro j hj
  rw [initial, ZMod.val_natCast_of_lt hj]

theorem reverse (x : ℕ) :
    backward x = encode (fun d => Parity.read x 0 (-d)) := by
  apply pack_congr
  intro j hj
  change _ = Parity.read x 0 (-↑j)
  rw [initial, reflected, ZMod.val_natCast_of_lt hj]

theorem read_circular (x : ℕ) (d : Digit 5) :
    (piece (circular x) (d.val*12) 12 : ℤ) =
      Parity.corr (fun j => Parity.read x 0 j) (fun j => Parity.read x 0 j) d := by
  have hh : ∀ j, Parity.read x 0 j < 8 := by
    intro j
    rw [initial]
    exact cell_small _ _
  rw [circular, first, reverse, coefficient hh hh, Parity.corr, overlap, Nat.cast_sum]
  simp only [Nat.cast_mul]

end ConductorDescent.Pentagon.Circle
