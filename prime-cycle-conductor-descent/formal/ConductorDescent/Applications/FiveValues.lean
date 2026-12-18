module

public import ConductorDescent.Applications.TimeConjugation

/-!
# Five values on an occupied label progression

A row contributes two isolated equations at its first and second
steps. We keep the contributions at steps three and four for the mixed equations.
If the three sums vanish, they still vanish after a common scaling of the five values.
-/

public section

namespace ConductorDescent.Progression

variable {K : Type*} [Field K] [CharP K 5]

/-- Values in the character field are unchanged by two conjugations. -/
@[expose]
def Stable (a : K) : Prop := bar K (bar K a) = a

/-- A root paired with its inverse under the time conjugation. -/
@[expose]
def Unitary (z : K) : Prop := z * bar K z = 1

/-- The three vanishing sums for the five values in progression order. -/
structure Five (a b c d e : K) : Prop where
  total : a + b + c + d + e = 0
  first : b * bar K a + c * bar K b + d * bar K c + e * bar K d = 0
  second : c * bar K a + d * bar K b + e * bar K c = 0

/-- The product sum at step three. -/
@[expose]
def third (a b d e : K) : K := d * bar K a + e * bar K b

/-- The sole product at step four. -/
@[expose]
def fourth (a e : K) : K := e * bar K a

variable {a b c d e z : K}

theorem Stable.mul (ha : Stable a) (hb : Stable b) : Stable (a * b) := by
  rw [Stable, map_mul, map_mul, ha, hb]

theorem Stable.div (ha : Stable a) (hb : Stable b) : Stable (a / b) := by
  rw [Stable, map_div₀, map_div₀, ha, hb]

theorem Unitary.ne (hz : Unitary z) : z ≠ 0 :=
  left_ne_zero_of_mul_eq_one hz

theorem Unitary.inverse (hz : Unitary z) : bar K z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right hz

theorem Unitary.stable (hz : Unitary z) : Stable z := by
  rw [Stable, hz.inverse, map_inv₀, hz.inverse, inv_inv]

theorem Unitary.pow (hz : Unitary z) (n : ℕ) : Unitary (z ^ n) := by
  rw [Unitary, map_pow, ← mul_pow, hz, one_pow]

theorem Five.divide (hf : Five a b c d e) (s : K) :
    Five (a / s) (b / s) (c / s) (d / s) (e / s) := by
  constructor
  · rw [← add_div, ← add_div, ← add_div, ← add_div, hf.total, zero_div]
  · simp only [map_div₀, div_mul_div_comm, ← add_div, hf.first, zero_div]
  simp only [map_div₀, div_mul_div_comm, ← add_div, hf.second, zero_div]

theorem unitary_of_primitive (h : IsPrimitiveRoot z 29) : Unitary z := by
  rw [Unitary, bar_primitive h, mul_inv_cancel₀ (h.ne_zero (by decide))]

omit [CharP K 5] in
theorem half_exponent (h : IsPrimitiveRoot z 29) : (z ^ 15) ^ 2 = z := by
  rw [← pow_mul, show 15 * 2 = 29 + 1 from rfl, pow_succ, h.pow_eq_one, one_mul]

end ConductorDescent.Progression
