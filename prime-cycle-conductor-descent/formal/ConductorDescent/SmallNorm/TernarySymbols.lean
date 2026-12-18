module

public import ConductorDescent.SmallNorm.TernaryProjection
public import ConductorDescent.SmallNorm.Generators

/-!
# Symbols for seventh powers at order eleven

Write a symbol as 15c + 3a + b. Its coset has representative H(c),
its fifth-root part has exponent a and its cubic part has exponent b.
For a list of phase parameters choose the first representative in
each coset. A parameter in a new coset then has both exponents zero.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

variable {H : ℕ → ℂ} {i j : ℕ} {x y z w : ℂ}

/-- Multiplication by the two roots in the local coordinates. -/
@[expose]
noncomputable def symbol (z w : ℂ) (H : ℕ → ℂ) (x : ℕ) :=
  H (x / 15) * z ^ (x / 3 % 5) * w ^ (x % 3)

theorem symbol_at (H : ℕ → ℂ) (z w : ℂ) (i a b : ℕ) (ha : a < 5) (hb : b < 3) :
    symbol z w H (15 * i + 3 * a + b) = H i * z ^ a * w ^ b := by
  unfold symbol
  rw [show (15 * i + 3 * a + b) / 15 = i by omega,
    show (15 * i + 3 * a + b) / 3 % 5 = a by omega,
    show (15 * i + 3 * a + b) % 3 = b by omega]

theorem symbol_power (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (H : ℕ → ℂ) (x : ℕ) : symbol z w H x ^ 15 = H (x / 15) ^ 15 := by
  rw [symbol, mul_pow, mul_pow,
    letter_of_dvd (by decide : 5 ∣ 15) (letter_pow hz.pow_eq_one),
    letter_of_dvd (by decide : 3 ∣ 15) (letter_pow hw.pow_eq_one), mul_one, mul_one]

theorem split_fifteen (h : x ^ 15 = 1) (hz : IsPrimitiveRoot z 5)
    (hw : IsPrimitiveRoot w 3) :
    ∃ a b : ℕ, a < 5 ∧ b < 3 ∧ z ^ a * w ^ b = x := by
  have five : (x ^ 6) ^ 5 = 1 := by
    rw [← pow_mul, show 6 * 5 = 15 * 2 by decide, pow_mul, h, one_pow]
  have three : (x ^ 10) ^ 3 = 1 := by
    rw [← pow_mul, show 10 * 3 = 15 * 2 by decide, pow_mul, h, one_pow]
  obtain ⟨a, ha, ea⟩ := hz.eq_pow_of_pow_eq_one five
  obtain ⟨b, hb, eb⟩ := hw.eq_pow_of_pow_eq_one three
  exact ⟨a, b, ha, hb, by rw [ea, eb, ← pow_add, show 6 + 10 = 15 + 1 by decide,
    pow_succ, h, one_mul]⟩

private theorem phase_exists (H : ℕ → ℂ) (i : ℕ) : ∃ j, H j ^ 15 = H i ^ 15 :=
  ⟨i, rfl⟩

/-- First position of the coset of the parameter at i. -/
noncomputable def first (H : ℕ → ℂ) (i : ℕ) := Nat.find (phase_exists H i)

theorem first_power (H : ℕ → ℂ) (i : ℕ) : H (first H i) ^ 15 = H i ^ 15 :=
  Nat.find_spec (phase_exists H i)

theorem first_le (H : ℕ → ℂ) (i : ℕ) : first H i ≤ i := Nat.find_min' _ rfl

theorem first_eq (h : H i ^ 15 = H j ^ 15) : first H i = first H j :=
  Nat.le_antisymm (Nat.find_min' _ ((first_power H j).trans h.symm))
    (Nat.find_min' _ ((first_power H i).trans h))

theorem first_first (H : ℕ → ℂ) (i : ℕ) : first H (first H i) = first H i :=
  first_eq (first_power H i)

theorem first_zero (H : ℕ → ℂ) : first H 0 = 0 := Nat.eq_zero_of_le_zero (first_le H 0)

theorem phase_position (nz : ∀ j, H j ≠ 0) (i : ℕ) :
    ∃ a b : ℕ, a < 5 ∧ b < 3 ∧ (first H i = i → a = 0 ∧ b = 0) ∧
      H (first H i) * root 5 ^ a * root 3 ^ b = H i := by
  by_cases eq : first H i = i
  · exact ⟨0, 0, by decide, by decide, fun _ => ⟨rfl, rfl⟩, by simp [eq]⟩
  have same : (H i / H (first H i)) ^ 15 = 1 := by
    rw [div_pow, first_power, div_self (pow_ne_zero _ (nz i))]
  obtain ⟨a, b, ha, hb, prod⟩ := split_fifteen same (root_primitive 5 (by decide))
    (root_primitive 3 (by decide))
  exact ⟨a, b, ha, hb, fun h => (eq h).elim, by
    rw [mul_assoc, prod, mul_div_cancel₀ _ (nz _)]⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
