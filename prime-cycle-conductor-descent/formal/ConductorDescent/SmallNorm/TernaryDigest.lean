module

public import ConductorDescent.SmallNorm.TernaryLags

/-!
# A cubic expression in the ten lag values

Modulo 2^140 − 1, the radix 2^14 has tenth power one. Evaluate
the centred coefficients at the radix and at its inverse square.
Squaring the first evaluation and multiplying by the second gives
a rotation invariant which changes sign under negation.

Only necessity is used. Opposite profiles have opposite values
of the invariant, but the converse is unnecessary.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Fin.CommRing Finset

/-- Residues modulo seven at the ten nonidentity lags. -/
abbrev Profile := Fin 10 → ZMod 7

/-- Modulus 2¹⁴⁰ − 1 for the cubic lag invariant. -/
@[expose]
def modulus : ℕ := 2 ^ 140 - 1

/-- Residue ring in which the tenth power of the radix is one. -/
abbrev Residue := ZMod modulus

/-- Base 2¹⁴ for evaluating the polynomial of lag values. -/
@[expose]
noncomputable def radix : Residue := 16384

theorem radix_ten : radix ^ 10 = 1 := by
  have eq : (16384 : ℕ) ^ 10 = modulus + 1 := by decide
  change ((16384 : ℕ) : Residue) ^ 10 = 1
  rw [← Nat.cast_pow, eq, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private theorem period (k : ℕ) (i j : Fin 10) :
    (radix ^ k) ^ (i + j).val = (radix ^ k) ^ i.val * (radix ^ k) ^ j.val := by
  have h : (radix ^ k) ^ 10 = 1 := by rw [pow_right_comm, radix_ten, one_pow]
  rw [Fin.val_add, ← pow_add]
  conv_rhs => arg 2; rw [← Nat.mod_add_div (i.val + j.val) 10]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

/-- Centred representative modulo seven shifted from −3 through 3 to 0 through 6. -/
@[expose]
def digit (x : ZMod 7) := (x + 3).val

theorem digit_neg (x : ZMod 7) : digit (-x) + digit x = 6 := by
  have t : ∀ y, digit (-y) + digit y = 6 := by decide
  exact t x

/-- Evaluation of the centred digits at a power of the radix. -/
@[expose]
noncomputable def evaluate (P : Profile) (k : ℕ) : Residue :=
  ∑ i, (radix ^ k) ^ i.val * (digit (P i) - 3 : Residue)

/-- An odd cubic expression in the centred lag values. -/
@[expose]
noncomputable def invariant (P : Profile) : Residue := evaluate P 1 ^ 2 * evaluate P 8

variable {P Q : Profile} {j : Fin 10}

theorem evaluate_shift (h : ∀ i, P i = Q (i + j)) (k : ℕ) :
    evaluate Q k = (radix ^ k) ^ j.val * evaluate P k := by
  rw [evaluate, evaluate, ← Equiv.sum_comp (Equiv.addRight j), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Equiv.coe_addRight, period, h]
  ring

theorem invariant_shift (h : ∀ i, P i = Q (i + j)) :
    invariant P = invariant Q := by
  have eq : ((radix ^ 1) ^ j.val) ^ 2 * (radix ^ 8) ^ j.val = 1 := by
    rw [pow_right_comm (radix ^ 1), ← mul_pow, ← pow_mul, ← pow_add,
      show 1 * 2 + 8 = 10 by decide, radix_ten, one_pow]
  rw [invariant, invariant, evaluate_shift h, evaluate_shift h, mul_pow, mul_mul_mul_comm,
    eq, one_mul]

theorem evaluate_neg (P : Profile) (k : ℕ) : evaluate (-P) k = -evaluate P k := by
  rw [evaluate, evaluate, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : (digit (-P i) : Residue) + digit (P i) = 6 := by
    rw [← Nat.cast_add, digit_neg]
    rfl
  rw [Pi.neg_apply]
  linear_combination (radix ^ k) ^ i.val * h

theorem invariant_neg (P : Profile) : invariant (-P) = -invariant P := by
  rw [invariant, invariant, evaluate_neg, evaluate_neg, neg_sq, mul_neg]

theorem invariant_opposite (h : ∀ i, P i + Q i = 0) :
    invariant P + invariant Q = 0 := by
  have eq : P = -Q := funext fun i => eq_neg_of_add_eq_zero_left (h i)
  rw [eq, invariant_neg, neg_add_cancel]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
