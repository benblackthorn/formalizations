module

public import ConductorDescent.Census24.Columns

/-!
# A cyclic weight for the pooled histogram

Modulo 256^(5r) - 1 the place values at 5x + rd are multiplicative
under simultaneous addition of time residues and digits. We only
need the implication from exact histogram counts to equality of
weighted sums, so a collision would merely retain extra children.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Modulus used at level r. -/
@[expose]
def modulus (r : ℕ) : ℕ := 256 ^ (5*r) - 1

/-- Weight of time j and digit d. -/
@[expose]
def atom (r j d : ℕ) : ℕ := 256 ^ ((5*j+r*d) % (5*r))

/-- The two natural signs of the cyclic weight. -/
@[expose]
def factor (r : ℕ) (neg : Bool) (x : ZMod 24) (d : ZMod 5) : ℕ :=
  if neg then atom r (-x).val (-d).val else atom r x.val d.val

/-- Sum the forward or reverse cyclic weights over the sites of one word. -/
@[expose]
def transform (r : ℕ) (neg : Bool) (w : Word) : ℕ :=
  ∑ x, factor r neg x (w x)

variable {r : ℕ}

theorem modulus_pos (hr : 0 < r) : 0 < modulus r :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))

private theorem period (r : ℕ) : (256 : ZMod (modulus r)) ^ (5*r) = 1 := by
  have ht : 256 ^ (5*r) = modulus r + 1 := by
    have h : 0 < 256 ^ (5*r) := Nat.pow_pos (by decide)
    unfold modulus
    omega
  have e := congrArg (Nat.cast : ℕ → ZMod (modulus r)) ht
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self,
    Nat.cast_one, zero_add] using e

private theorem residue (r n : ℕ) :
    (256 : ZMod (modulus r)) ^ (n % (5*r)) = 256 ^ n := by
  conv_rhs => arg 2; rw [← Nat.mod_add_div n (5*r)]
  rw [pow_add, pow_mul, period, one_pow, mul_one]

theorem atom_cast (r j d : ℕ) :
    (atom r j d : ZMod (modulus r)) = 256 ^ (5*j+r*d) := by
  rw [atom, Nat.cast_pow, Nat.cast_ofNat, residue]

private theorem add_mod (hr : r ∣ 24) (x y : ZMod 24) (d e : ZMod 5) :
    5*(x+y).val+r*(d+e).val ≡ (5*x.val+r*d.val)+(5*y.val+r*e.val) [MOD 5*r] := by
  have hx := Nat.ModEq.mul_left' 5 ((Nat.mod_modEq (x.val+y.val) 24).of_dvd hr)
  have hd := Nat.ModEq.mul_right' r (Nat.mod_modEq (d.val+e.val) 5)
  rw [Nat.mul_comm ((d.val+e.val)%5) r, Nat.mul_comm (d.val+e.val) r] at hd
  rw [ZMod.val_add, ZMod.val_add, Nat.add_add_add_comm,
    ← Nat.mul_add, ← Nat.mul_add]
  exact hx.add hd

theorem atom_mul (hr : r ∣ 24) (x y : ZMod 24) (d e : ZMod 5) :
    (atom r x.val d.val : ZMod (modulus r)) * atom r y.val e.val =
      atom r (x+y).val (d+e).val := by
  rw [atom_cast, atom_cast, ← pow_add, atom, Nat.cast_pow, Nat.cast_ofNat,
    show (5*(x+y).val+r*(d+e).val) % (5*r) =
        ((5*x.val+r*d.val)+(5*y.val+r*e.val)) % (5*r) from add_mod hr x y d e,
    residue]

end ConductorDescent.Census24
