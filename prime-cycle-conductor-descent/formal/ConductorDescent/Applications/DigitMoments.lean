module

public import ConductorDescent.Applications.VanishingDigits
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Second moments of exponent digits

In a vanishing list over a power of five the five lifts of an offset contribute
zero to the second moment modulo five. This applies both to completed rows and
to the two lists of differences pooled at a nonzero lag.
-/

public section

namespace ConductorDescent

/-- Removing a multiple of five before taking a low digit does not alter it. -/
theorem residue_period {m : ℕ} (h : 5 ∣ m) (j : ℕ) :
    ((j % m : ℕ) : ZMod 5) = j := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ h

private theorem five_square_sum (r s : ZMod 5) :
    ∑ i : Fin 5, (r + s * (i.val : ZMod 5)) ^ 2 = 0 := by
  revert r s
  decide

/-- The exponent digits of a vanishing sum have second moment zero modulo five.
Exponents need not be reduced before taking the moment. -/
theorem digit_square_sum {ι : Type*} [Fintype ι] {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) (e : ι → ℕ) (hz : ∑ x, ζ ^ e x = 0) :
    ∑ x, (e x : ZMod 5) ^ 2 = 0 := by
  refine transfer_prime_power (by decide) hζ (fun k => (k : ZMod 5) ^ 2) ?_ ?_ e hz
  · intro x
    rw [residue_period (dvd_pow_self _ (Nat.succ_ne_zero n))]
  · intro r _
    simp_rw [Nat.cast_add, Nat.cast_mul]
    exact five_square_sum _ _

/-- Adding exponent zero to a row of sum negative one gives a vanishing sum. -/
theorem row_digit_square_sum {ι : Type*} [Fintype ι] {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) {W : ι → ℂ} (hs : rowSum W = -1)
    (e : ι → ℕ) (he : ∀ x, W x = ζ ^ e x) :
    ∑ x, (e x : ZMod 5) ^ 2 = 0 := by
  have ht := transfer_row hs e he (fun k => (k : ZMod 5) ^ 2) (digit_square_sum hζ)
  simpa using ht

end ConductorDescent
