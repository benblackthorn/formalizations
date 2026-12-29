module

public import BHP3GaussAddresses

public section

/- Apply both witnesses through the same integral phase. The final target
is any domain S with a specified faithful embedding of the base field;
it need not carry an automorphism sending its root to the square. -/
namespace BHP3Rect.Integral
open BHP3Rect.Gauss

variable {S : Type*} [CommRing S]

private theorem period (g : S) (hg : g^5 = 1) (n : ℕ) : g^(n%5) = g^n := by
  calc
    _ = g^(n%5) * (g^5)^(n/5) := by rw [hg, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- Character obtained by raising a fifth root to residue exponents. -/
@[expose] def powers (g : S) (hg : g^5 = 1) : Phase S where
  val x := g^x.val
  zero := by
    rw [show (0 : F).val = 0 by decide, pow_zero]
  add x y := by
    have h : ∀ i j : F, (i+j).val = (i.val + j.val)%5 := by decide
    change g^(x+y).val = g^x.val * g^y.val
    rw [h, period g hg, pow_add]

theorem powers_one (g : S) (hg : g^5 = 1) : (powers g hg).val 1 = g := by
  change g^(1 : F).val = g
  rw [show (1 : F).val = 1 by decide, pow_one]

variable {K : Type*} [Field K] [CharZero K] {z : K}

end BHP3Rect.Integral
