module

public import ConductorDescent.SmallNorm.TernaryDirections

/-!
# The three sides and their inverses

The product of the three directed ratios is one. No side can
therefore lie in the inverse class of another. When the three
fifteenth powers coincide, the fifth powers can be neither all
equal nor all distinct.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases

variable {P : Tally} {q x y z : ℂ}

private theorem no_inverse (a : Axis y) (hz : Axis z) (prod : x * y * z = 1) :
    x ^ 15 ≠ (z⁻¹) ^ 15 := by
  intro eq
  have h := congrArg (· ^ 15) prod
  rw [mul_pow, mul_pow, one_pow, eq, mul_comm ((z⁻¹) ^ 15), mul_assoc,
    ← mul_pow, inv_mul_cancel₀ hz.nz, one_pow, mul_one] at h
  exact a.far h

private theorem complete_cubic {a b c : ℂ} (ha : a ^ 3 = c ^ 3) (hb : b ^ 3 = c ^ 3)
    (ac : a ≠ c) (bc : b ≠ c) (ab : a ≠ b) : a * b = c ^ 2 := by
  have left : a ^ 2 + a * c + c ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show (a - c) * (a ^ 2 + a * c + c ^ 2) = 0 by
      linear_combination ha)).resolve_left (sub_ne_zero.mpr ac)
  have right : b ^ 2 + b * c + c ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show (b - c) * (b ^ 2 + b * c + c ^ 2) = 0 by
      linear_combination hb)).resolve_left (sub_ne_zero.mpr bc)
  have s : a + b + c = 0 := by
    apply (mul_eq_zero.mp (show (a - b) * (a + b + c) = 0 by
      linear_combination left - right)).resolve_left (sub_ne_zero.mpr ab)
  linear_combination a * s - left

namespace Triangle

variable (p : Triangle P x y z)
include p

theorem left_ne : x ^ 15 ≠ (z⁻¹) ^ 15 := no_inverse p.right p.long p.product

theorem right_ne : y ^ 15 ≠ (z⁻¹) ^ 15 :=
  no_inverse p.left p.long (by rw [mul_comm y x, p.product])

theorem flip : Triangle P y x z :=
  ⟨p.right, p.left, p.long, by rw [mul_comm y x, p.product],
    fun n h q a => by rw [p.count n h q a, add_comm (hit n q x)]⟩

theorem product_five : x ^ 5 * y ^ 5 * z ^ 5 = 1 := by
  rw [← mul_pow, ← mul_pow, p.product, one_pow]

theorem not_equal (left : x ^ 5 = z ^ 5) (right : y ^ 5 = z ^ 5) : False := by
  have eq := p.product_five
  rw [left, right, ← sq, ← pow_succ, ← pow_mul] at eq
  exact p.long.far eq

theorem not_distinct (left : x ^ 15 = z ^ 15) (right : y ^ 15 = z ^ 15)
    (lx : x ^ 5 ≠ z ^ 5) (ly : y ^ 5 ≠ z ^ 5) (ne : x ^ 5 ≠ y ^ 5) : False := by
  rw [show 15 = 5 * 3 from rfl, pow_mul, pow_mul z] at left
  rw [show 15 = 5 * 3 from rfl, pow_mul, pow_mul z] at right
  have eq := p.product_five
  rw [complete_cubic left right lx ly ne, ← pow_succ, ← pow_mul] at eq
  exact p.long.far eq

theorem inverse_total (e : q ^ 15 = (z⁻¹) ^ 15) (a : Axis q) : P 15 q = 2 := by
  rw [p.count 15 (.inr rfl) q a, hit_neg (show x ^ 15 ≠ q ^ 15 by rw [e]; exact p.left_ne),
    hit_neg (show y ^ 15 ≠ q ^ 15 by rw [e]; exact p.right_ne),
    hit_neg (show z ^ 15 ≠ q ^ 15 by rw [e]; exact p.long.apart), hit_pos e.symm]

theorem inverse_column : P 5 z⁻¹ = 2 := by
  rw [p.count 5 (.inl rfl) z⁻¹ p.long.inv, hit_neg (lift_ne p.left_ne),
    hit_neg (lift_ne p.right_ne), hit_neg (lift_ne p.long.apart), hit_self]

theorem principal : P 15 z = hit 15 z x + hit 15 z y + 3 ∧
    P 5 z = hit 5 z x + hit 5 z y + 3 := by
  rw [p.count 15 (.inr rfl) z p.long, p.count 5 (.inl rfl) z p.long,
    hit_neg p.long.apart.symm, hit_neg (lift_ne p.long.apart.symm), hit_self, hit_self]
  exact ⟨rfl, rfl⟩

theorem bound (a : Axis q) : P 5 q ≤ P 15 q := by
  rw [p.count 15 (.inr rfl) q a, p.count 5 (.inl rfl) q a]
  have := hit_bound x q
  have := hit_bound y q
  have := hit_bound z q
  have := hit_bound z⁻¹ q
  omega

theorem short (a : Axis q) (ne : q ^ 15 ≠ z ^ 15) (other : q ^ 15 ≠ (z⁻¹) ^ 15) :
    P 15 q = hit 15 q x + hit 15 q y := by
  rw [p.count 15 (.inr rfl) q a, hit_neg ne.symm, hit_neg other.symm]
  simp

theorem small (a : Axis q) (ne : q ^ 15 ≠ z ^ 15) : P 15 q ≤ 2 := by
  by_cases eq : q ^ 15 = (z⁻¹) ^ 15
  · exact (p.inverse_total eq a).le
  rw [p.short a ne eq]
  exact Nat.add_le_add (hit_le _ _ _) (hit_le _ _ _)

end Triangle

end ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases
