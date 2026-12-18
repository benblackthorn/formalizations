module

public import ConductorDescent.Applications.PentagonProduct
public import ConductorDescent.Applications.PentagonResidue

/-!
# Parallel modular operations

A projected row uses short field sums and their products.
The opposite score subtracts the original product from the
fixed total of fifty.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Add representatives smaller than p. -/
@[expose]
def plus (p n : ℕ) (x y : Bits) : Bits :=
  residue p n 1 (add (low n x) (low n y) 0)

/-- Multiply representatives smaller than p. -/
@[expose]
def product (p n : ℕ) (x y : Bits) : Bits :=
  residue p n n (times n x y n)

/-- Subtract a representative from fifty, modulo p. -/
@[expose]
def opposite (p n : ℕ) (x : Bits) : Bits :=
  residue p n 1 (subtract (n+1) (fill (p+50)) (low n x))

variable {i p n : ℕ} {x y : Bits}

theorem read_plus (hi : i < width) (hp : p ≤ 2^n)
    (hx : value x n i < p) (hy : value y n i < p) :
    value (plus p n x y) n i = (value x n i + value y n i) % p := by
  have ht : value (low n x) (n+1) i + value (low n y) (n+1) i < p * 2^1 := by
    rw [read_low _ (by omega), read_low _ (by omega), pow_one]
    omega
  have hb : p * 2^1 ≤ 2^(n+1) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hp
  have hs := add_exact (ht.trans_le hb)
  rw [plus, read_residue hi hp (hs.trans_lt ht), hs, read_low _ (by omega),
    read_low _ (by omega)]

theorem read_product (hi : i < width) (hp : p ≤ 2^n) (hx : value x n i < p) :
    value (product p n x y) n i = value x n i * value y n i % p := by
  have he := read_times x y i (n := n) (k := n) le_rfl
  have ht := Nat.mul_lt_mul_of_lt_of_lt hx (read_lt y n i)
  rw [product, read_residue hi hp (he.trans_lt ht), he]

theorem read_opposite (hi : i < width) (hp : p ≤ 2^n) (hl : 50 < p)
    (hx : value x n i < p) :
    value (opposite p n x) n i = (p+50 - value x n i) % p := by
  have hb : p+50 < 2^(n+1) := by rw [pow_succ]; omega
  have hs : value (subtract (n+1) (fill (p+50)) (low n x)) (n+1) i =
      p+50 - value x n i := by
    rw [read_subtract hi, read_fill hi hb, read_low _ (by omega), ite_eq_left (by omega)]
  have ht : p+50 - value x n i < p * 2^1 := by rw [pow_one]; omega
  rw [opposite, read_residue hi hp (hs.trans_lt ht), hs]

end ConductorDescent.Pentagon.Binary
