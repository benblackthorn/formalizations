module

public import ConductorDescent.Basic.BitFields
public import ConductorDescent.Applications.DigitScalars

/-!
# Packing coefficients in adjacent fields

At a fixed bit position within each field, the packed word
represents a coefficient vector. Extracting the j-th field
or collecting the fields into a word does not mix positions.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Sum over the first n entries. -/
@[expose]
def total (v : ℕ → Lanes) : ℕ → Lanes
  | 0 => blank
  | n + 1 => plus (total v n) (v n)

/-- Read field j at bit p, with field width w. -/
@[expose]
def coeff (w p j : ℕ) (x : Lanes) : ZMod 5 := x.atBit (j * w + p)

/-- Move the indicated field to the low end. -/
@[expose]
def get (w j : ℕ) (x : Lanes) : Lanes :=
  dsimp% only [NatOps.mul, NatOps.shr]
    ⟨x.nz >>> (j * w), x.two >>> (j * w), x.neg >>> (j * w)⟩

/-- A vector with n fields of width w. -/
@[expose]
def collect (w : ℕ) (f : ℕ → Lanes) (n : ℕ) : Lanes :=
  ⟨pack w (fun i => (f i).nz) n, pack w (fun i => (f i).two) n,
    pack w (fun i => (f i).neg) n⟩

theorem at_total (f : ℕ → Lanes) (n p : ℕ) :
    (total f n).atBit p = ∑ i ∈ Finset.range n, (f i).atBit p := by
  induction n with
  | zero => simp [total, at_blank]
  | succ n ih => rw [total, at_plus, ih, Finset.sum_range_succ]

theorem at_get (w p j : ℕ) (x : Lanes) : (get w j x).atBit p = coeff w p j x := by
  simp only [Lanes.atBit, get, ← NatOps.mul, ← NatOps.shr, Nat.testBit_shiftRight, coeff]

variable {w p j n : ℕ}

theorem coeff_collect (hp : p < w) (hj : j < n) (f : ℕ → Lanes) :
    coeff w p j (collect w f n) = (f j).atBit p := by
  simp only [coeff, collect, Lanes.atBit, pack_bit hp, ite_eq_left hj]

end ConductorDescent.DigitCheck
