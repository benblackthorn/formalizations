module

public import ConductorDescent.Applications.PentagonCarry

/-!
# Reduction by binary division

Subtract a descending sequence of multiples of the modulus
where possible. At each step the current width drops by one.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Reduce a value smaller than p times two to the k by p. -/
@[expose]
def residue (p n : ℕ) : ℕ → Bits → Bits
  | 0, x => x
  | k+1, x => residue p n k (subtract (n+k+1) x (fill (p * 2^k)))

variable {i p n k : ℕ} {x : Bits}

private theorem sub_mod {m : ℕ} (h : p * 2^k ≤ m) :
    (m - p * 2^k) % p = m % p := by
  nth_rw 2 [← Nat.sub_add_cancel h]
  rw [Nat.add_mul_mod_self_left]

theorem read_residue (hi : i < width) (hp : p ≤ 2^n)
    (hx : value x (n+k) i < p * 2^k) :
    value (residue p n k x) n i = value x (n+k) i % p := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, mul_one] at hx
    rw [residue, Nat.mod_eq_of_lt hx]
    rfl
  | succ k ih =>
    have hb : p * 2^k ≤ 2^(n+k) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hp
    rw [← Nat.add_assoc, pow_succ, ← Nat.mul_assoc] at hx
    let y := subtract (n+k+1) x (fill (p * 2^k))
    have he : value y (n+k+1) i =
        if p * 2^k ≤ value x (n+k+1) i then value x (n+k+1) i - p * 2^k
        else value x (n+k+1) i := by
      unfold y
      rw [read_subtract hi, read_fill hi (by rw [pow_succ]; omega)]
    have hs : value y (n+k+1) i < p * 2^k := by rw [he]; split <;> omega
    have hy := read_shorten y (hs.trans_le hb)
    rw [residue, ← Nat.add_assoc, ih (hy.trans_lt hs), hy, he]
    split
    · exact sub_mod (by assumption)
    rfl

end ConductorDescent.Pentagon.Binary
