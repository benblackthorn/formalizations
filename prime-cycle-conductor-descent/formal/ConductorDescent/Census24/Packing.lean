module

public import ConductorDescent.Census24.Storage

/-!
# Reading three entries together

The product of the two extracted components is the complete
row score modulo the cyclic weight modulus.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Multiply the low and high components and reduce. -/
@[expose]
def finish (r z : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.land z (Nat.sub (2 ^ bits r) 1))
    (Nat.shiftRight z (bits r))) (modulus r)

theorem finish_lt {r : ℕ} (hr : 0 < r) (z : ℕ) : finish r z < modulus r :=
  Nat.mod_lt _ (modulus_pos hr)

private theorem finish_add (r x y : ℕ) (hx : x < 2 ^ bits r) :
    (finish r (x+2^bits r*y) : ZMod (modulus r)) = (x : ZMod (modulus r)) * y := by
  let z := x+2^bits r*y
  change (↑((z &&& (2^bits r-1)) * (z >>> bits r) % modulus r) : ZMod (modulus r)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  dsimp only [z]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add,
    ZMod.natCast_mod, Nat.cast_mul]

theorem finish_three {r : ℕ} (hr : 0 < r) (x y z a b c : ℕ) :
    (finish r (together r x a + together r y b + together r z c) : ZMod (modulus r)) =
      ↑(x+y+z) * ↑(a+b+c) := by
  have hp := modulus_pos hr
  have hi := slack r
  have h : x % modulus r + y % modulus r + z % modulus r < 2 ^ bits r := by
    have hx := Nat.mod_lt x hp
    have hy := Nat.mod_lt y hp
    have hz := Nat.mod_lt z hp
    omega
  rw [together_eq, together_eq, together_eq,
    Nat.add_add_add_comm (x % modulus r),
    ← Nat.mul_add, Nat.add_add_add_comm, ← Nat.mul_add, finish_add _ _ _ h]
  simp only [Nat.cast_add, ZMod.natCast_mod]

end ConductorDescent.Census24
