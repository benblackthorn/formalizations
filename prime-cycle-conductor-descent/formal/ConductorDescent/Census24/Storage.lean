module

public import ConductorDescent.Census24.Weights

/-!
# Packed tables

The low member comes first. One shift and a mask retrieve the
requested member. The width is chosen for the sum of three
transforms, leaving no carry from the forward part to the reverse.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Pack entries at a fixed stride in bits. -/
@[expose]
def table (s : ℕ) (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (f start) (Nat.shiftLeft (table s f (start+1) n) s)

/-- Read an entry of a table. -/
@[expose]
def fetch (s t i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight t (Nat.mul s i)) (Nat.sub (2 ^ s) 1)

variable {s n i : ℕ}

theorem fetch_div (s t i : ℕ) : fetch s t i = t / (2^s)^i % (2^s) := by
  change (t >>> (s*i)) &&& (2^s - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

theorem fetch_table (f : ℕ → ℕ) (start : ℕ) (h : ∀ j, f j < 2^s) (hi : i < n) :
    fetch s (table s f start n) i = f (start+i) := by
  rw [fetch_div]
  induction n generalizing i start with
  | zero => omega
  | succ n ih =>
    change (f start + (table s f (start+1) n <<< s)) / (2^s)^i % (2^s) = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h _), Nat.add_zero]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (h _), Nat.zero_add, ih _ (by omega)]
      exact congrArg f (by omega)

/-- Number of bits for three residues of the convolution modulus. -/
@[expose]
def bits (r : ℕ) : ℕ := 40*r+2

theorem slack (r : ℕ) : 3 * modulus r < 2 ^ bits r := by
  have he : 2 ^ bits r = (256 ^ (5*r)) * 4 := by
    rw [bits, pow_add, show 40*r = 8 * (5*r) by omega, pow_mul]
    rfl
  have hp : 0 < 256 ^ (5*r) := Nat.pow_pos (by decide)
  rw [he, modulus]
  omega

/-- Pack both transforms after reducing each separately. -/
@[expose]
def together (r x y : ℕ) : ℕ :=
  Nat.add (Nat.mod x (modulus r))
    (Nat.shiftLeft (Nat.mod y (modulus r)) (bits r))

theorem together_eq (r x y : ℕ) :
    together r x y = x % modulus r + 2 ^ bits r * (y % modulus r) := by
  change x % modulus r + ((y % modulus r) <<< bits r) = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem together_lt {r : ℕ} (hr : 0 < r) (x y : ℕ) :
    together r x y < 2 ^ (2 * bits r) := by
  have ht := slack r
  have hx := Nat.mod_lt x (modulus_pos hr)
  have hy := Nat.mod_lt y (modulus_pos hr)
  have he := Nat.mul_le_mul_left (2 ^ bits r)
    (show y % modulus r + 1 ≤ 2 ^ bits r by omega)
  rw [Nat.mul_succ] at he
  rw [together_eq, two_mul, pow_add]
  omega

end ConductorDescent.Census24
